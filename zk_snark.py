#!/usr/bin/env python3
"""
R1CS-to-QAP Zero-Knowledge Proof (SNARK-Style) System in Pure Python.

Features:
- Prime finite field F_p arithmetic (+, -, *, /, pow, modular inverse)
- Polynomial ring F_p[x] (Lagrange interpolation, multiplication, exact division, Horner eval)
- Real prime-order Elliptic Curve group (BN254 / alt_bn128 G1: y^2 = x^3 + 3 over F_q)
  with Jacobian projective arithmetic, Pippenger multi-scalar multiplication,
  Miller-Rabin primality check, and hash-to-curve generators (G, H, G_0..G_d)
- Transparent Pedersen scalar and vector polynomial commitments
- High-level Arithmetic Circuit Builder -> R1CS (L, R, O) -> QAP (U, V, W, Z) compiler
- Zero-knowledge blinded QAP Prover, single-proof Verifier, and randomized batch_verify
- Built-in circuits including Cubic, Semiprime Factorization, MiMC-Feistel Preimage,
  and depth-3 Binary Merkle Tree Membership over MiMC-Feistel compression

Zero external dependencies, pure Python 3.12+.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import secrets
import time
from typing import Callable, Dict, List, Optional, Sequence, Tuple, Union


def is_probable_prime(n: int, rounds: int = 24) -> bool:
    """Deterministic/probabilistic Miller-Rabin primality test."""
    if n < 2:
        return False
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small_primes:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for i in range(rounds):
        a = small_primes[i] if i < len(small_primes) else (2 + (i * 1000003) % (n - 3))
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


class FieldElement:
    """Element of a prime finite field F_p."""

    __slots__ = ("val", "p")

    def __init__(self, val: int, p: int) -> None:
        self.val: int = val % p
        self.p: int = p

    def _coerce(self, other: Union[int, FieldElement]) -> int:
        if isinstance(other, FieldElement):
            if other.p != self.p:
                raise ValueError("Field modulus mismatch")
            return other.val
        if isinstance(other, int):
            return other % self.p
        return NotImplemented

    def __add__(self, other: Union[int, FieldElement]) -> FieldElement:
        ov = self._coerce(other)
        if ov is NotImplemented:
            return NotImplemented
        return FieldElement((self.val + ov) % self.p, self.p)

    def __radd__(self, other: int) -> FieldElement:
        return FieldElement((other + self.val) % self.p, self.p)

    def __sub__(self, other: Union[int, FieldElement]) -> FieldElement:
        ov = self._coerce(other)
        if ov is NotImplemented:
            return NotImplemented
        return FieldElement((self.val - ov) % self.p, self.p)

    def __rsub__(self, other: int) -> FieldElement:
        return FieldElement((other - self.val) % self.p, self.p)

    def __neg__(self) -> FieldElement:
        return FieldElement((-self.val) % self.p, self.p)

    def __mul__(self, other: Union[int, FieldElement]) -> FieldElement:
        ov = self._coerce(other)
        if ov is NotImplemented:
            return NotImplemented
        return FieldElement((self.val * ov) % self.p, self.p)

    def __rmul__(self, other: int) -> FieldElement:
        return FieldElement((other * self.val) % self.p, self.p)

    def inv(self) -> FieldElement:
        if self.val == 0:
            raise ZeroDivisionError("Cannot invert 0 in F_p")
        return FieldElement(pow(self.val, -1, self.p), self.p)

    def __truediv__(self, other: Union[int, FieldElement]) -> FieldElement:
        ov = self._coerce(other)
        if ov is NotImplemented:
            return NotImplemented
        if ov == 0:
            raise ZeroDivisionError("Division by 0 in F_p")
        return FieldElement((self.val * pow(ov, -1, self.p)) % self.p, self.p)

    def __rtruediv__(self, other: int) -> FieldElement:
        return FieldElement((other * pow(self.val, -1, self.p)) % self.p, self.p)

    def __pow__(self, exp: int) -> FieldElement:
        if exp < 0:
            return self.inv() ** (-exp)
        return FieldElement(pow(self.val, exp, self.p), self.p)

    def __eq__(self, other: object) -> bool:
        if isinstance(other, FieldElement):
            return self.p == other.p and self.val == other.val
        if isinstance(other, int):
            return self.val == (other % self.p)
        return False

    def __repr__(self) -> str:
        return f"F({self.val})"


class Polynomial:
    """Univariate polynomial over F_p stored as ascending coefficients [c0, c1, ..., cd]."""

    def __init__(self, coeffs: Sequence[int], p: int) -> None:
        self.p: int = p
        c = [int(x) % p for x in coeffs]
        while len(c) > 1 and c[-1] == 0:
            c.pop()
        self.coeffs: List[int] = c if c else [0]

    @property
    def degree(self) -> int:
        if len(self.coeffs) == 1 and self.coeffs[0] == 0:
            return -1
        return len(self.coeffs) - 1

    def is_zero(self) -> bool:
        return len(self.coeffs) == 1 and self.coeffs[0] == 0

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Polynomial) and self.p == other.p and self.coeffs == other.coeffs

    def __add__(self, other: Polynomial) -> Polynomial:
        assert self.p == other.p
        n = max(len(self.coeffs), len(other.coeffs))
        out = [0] * n
        for i in range(n):
            a = self.coeffs[i] if i < len(self.coeffs) else 0
            b = other.coeffs[i] if i < len(other.coeffs) else 0
            out[i] = (a + b) % self.p
        return Polynomial(out, self.p)

    def __sub__(self, other: Polynomial) -> Polynomial:
        assert self.p == other.p
        n = max(len(self.coeffs), len(other.coeffs))
        out = [0] * n
        for i in range(n):
            a = self.coeffs[i] if i < len(self.coeffs) else 0
            b = other.coeffs[i] if i < len(other.coeffs) else 0
            out[i] = (a - b) % self.p
        return Polynomial(out, self.p)

    def __neg__(self) -> Polynomial:
        return Polynomial([(-c) % self.p for c in self.coeffs], self.p)

    def scale(self, s: int) -> Polynomial:
        s_mod = s % self.p
        if s_mod == 0:
            return Polynomial([0], self.p)
        return Polynomial([(c * s_mod) % self.p for c in self.coeffs], self.p)

    def __mul__(self, other: Union[Polynomial, int]) -> Polynomial:
        if isinstance(other, int):
            return self.scale(other)
        assert self.p == other.p
        if self.is_zero() or other.is_zero():
            return Polynomial([0], self.p)
        out = [0] * (len(self.coeffs) + len(other.coeffs) - 1)
        p = self.p
        for i, a in enumerate(self.coeffs):
            if a == 0:
                continue
            for j, b in enumerate(other.coeffs):
                if b != 0:
                    out[i + j] = (out[i + j] + a * b) % p
        return Polynomial(out, p)

    def eval(self, x: int) -> int:
        """Evaluate polynomial at x via Horner's method."""
        p = self.p
        x_mod = x % p
        acc = 0
        for c in reversed(self.coeffs):
            acc = (acc * x_mod + c) % p
        return acc

    def divmod(self, divisor: Polynomial) -> Tuple[Polynomial, Polynomial]:
        """Polynomial Euclidean division in F_p[x]: self = q * divisor + r."""
        assert self.p == divisor.p
        if divisor.is_zero():
            raise ZeroDivisionError("Polynomial division by zero")
        p = self.p
        rem = list(self.coeffs)
        d_deg = divisor.degree
        d_lead_inv = pow(divisor.coeffs[-1], -1, p)
        if self.degree < d_deg:
            return Polynomial([0], p), Polynomial(rem, p)

        q = [0] * (self.degree - d_deg + 1)
        for i in range(self.degree - d_deg, -1, -1):
            coef = rem[i + d_deg]
            if coef != 0:
                factor = (coef * d_lead_inv) % p
                q[i] = factor
                for j in range(d_deg + 1):
                    rem[i + j] = (rem[i + j] - factor * divisor.coeffs[j]) % p
        return Polynomial(q, p), Polynomial(rem, p)

    def exact_div(self, divisor: Polynomial) -> Polynomial:
        q, r = self.divmod(divisor)
        if not r.is_zero():
            raise ValueError(f"Non-zero remainder in exact polynomial division (deg {r.degree})")
        return q

    def padded_coeffs(self, length: int) -> List[int]:
        if len(self.coeffs) > length:
            raise ValueError(f"Polynomial degree {self.degree} exceeds commitment capacity {length - 1}")
        return self.coeffs + [0] * (length - len(self.coeffs))

    def __repr__(self) -> str:
        return f"Poly(deg={self.degree})"


def vanishing_poly(domain: Sequence[int], p: int) -> Polynomial:
    """Compute Z(x) = prod_{d in domain} (x - d) in F_p[x]."""
    poly = Polynomial([1], p)
    for d in domain:
        poly = poly * Polynomial([(-d) % p, 1], p)
    return poly


def lagrange_interpolate(points: Sequence[Tuple[int, int]], p: int) -> Polynomial:
    """Interpolate unique polynomial of degree < len(points) passing through (x_i, y_i)."""
    xs = [pt[0] % p for pt in points]
    ys = [pt[1] % p for pt in points]
    n = len(xs)
    total = vanishing_poly(xs, p)
    result = Polynomial([0], p)

    for i in range(n):
        if ys[i] == 0:
            continue
        denom = 1
        xi = xs[i]
        for j in range(n):
            if i != j:
                denom = (denom * (xi - xs[j])) % p
        scale = (ys[i] * pow(denom, -1, p)) % p
        basis_num = total.exact_div(Polynomial([(-xi) % p, 1], p))
        result = result + basis_num.scale(scale)

    return result


BN254_Q = 21888242871839275222246405745257275088696311157297823662689037894645226208583
BN254_R = 21888242871839275222246405745257275088548364400416034343698204186575808495617
BN254_B = 3
BN254_G_AFFINE = (1, 2)


class ECPoint:
    """Point on BN254 G1 (y^2 = x^3 + 3 mod q) stored in Jacobian coordinates (X, Y, Z)."""

    __slots__ = ("X", "Y", "Z")

    def __init__(self, X: int, Y: int, Z: int = 1) -> None:
        self.X = X % BN254_Q
        self.Y = Y % BN254_Q
        self.Z = Z % BN254_Q

    @staticmethod
    def infinity() -> ECPoint:
        return ECPoint(0, 1, 0)

    def is_infinity(self) -> bool:
        return self.Z == 0

    def to_affine(self) -> Optional[Tuple[int, int]]:
        if self.Z == 0:
            return None
        if self.Z == 1:
            return (self.X, self.Y)
        z_inv = pow(self.Z, -1, BN254_Q)
        z_inv2 = (z_inv * z_inv) % BN254_Q
        x = (self.X * z_inv2) % BN254_Q
        y = (self.Y * z_inv2 * z_inv) % BN254_Q
        return (x, y)

    def is_on_curve(self) -> bool:
        if self.Z == 0:
            return True
        aff = self.to_affine()
        assert aff is not None
        x, y = aff
        return (y * y - (x * x * x + BN254_B)) % BN254_Q == 0

    def __neg__(self) -> ECPoint:
        if self.Z == 0:
            return self
        return ECPoint(self.X, (-self.Y) % BN254_Q, self.Z)

    def double(self) -> ECPoint:
        if self.Z == 0 or self.Y == 0:
            return EC_INF
        q = BN254_Q
        X1, Y1, Z1 = self.X, self.Y, self.Z
        A = (X1 * X1) % q
        B = (Y1 * Y1) % q
        C = (B * B) % q
        D = (4 * X1 * B) % q
        E = (3 * A) % q
        X3 = (E * E - 2 * D) % q
        Y3 = (E * (D - X3) - 8 * C) % q
        Z3 = (2 * Y1 * Z1) % q
        return ECPoint(X3, Y3, Z3)

    def __add__(self, other: ECPoint) -> ECPoint:
        if self.Z == 0:
            return other
        if other.Z == 0:
            return self
        q = BN254_Q
        Z1Z1 = (self.Z * self.Z) % q
        Z2Z2 = (other.Z * other.Z) % q
        U1 = (self.X * Z2Z2) % q
        U2 = (other.X * Z1Z1) % q
        S1 = (self.Y * other.Z * Z2Z2) % q
        S2 = (other.Y * self.Z * Z1Z1) % q
        if U1 == U2:
            if S1 != S2:
                return EC_INF
            return self.double()
        H = (U2 - U1) % q
        R = (S2 - S1) % q
        H2 = (H * H) % q
        H3 = (H * H2) % q
        V = (U1 * H2) % q
        X3 = (R * R - H3 - 2 * V) % q
        Y3 = (R * (V - X3) - S1 * H3) % q
        Z3 = (H * self.Z * other.Z) % q
        return ECPoint(X3, Y3, Z3)

    def __sub__(self, other: ECPoint) -> ECPoint:
        return self + (-other)

    def __mul__(self, scalar: int) -> ECPoint:
        k = scalar % BN254_R
        if k == 0 or self.Z == 0:
            return EC_INF
        acc = EC_INF
        addend = self
        while k > 0:
            if k & 1:
                acc = acc + addend
            addend = addend.double()
            k >>= 1
        return acc

    def __rmul__(self, scalar: int) -> ECPoint:
        return self.__mul__(scalar)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, ECPoint):
            return False
        if self.Z == 0 or other.Z == 0:
            return self.Z == 0 and other.Z == 0
        q = BN254_Q
        z1z1 = (self.Z * self.Z) % q
        z2z2 = (other.Z * other.Z) % q
        if (self.X * z2z2 - other.X * z1z1) % q != 0:
            return False
        return (self.Y * other.Z * z2z2 - other.Y * self.Z * z1z1) % q == 0

    def to_bytes(self) -> bytes:
        aff = self.to_affine()
        if aff is None:
            return b"\x00" * 64
        x, y = aff
        return x.to_bytes(32, "big") + y.to_bytes(32, "big")

    def __repr__(self) -> str:
        aff = self.to_affine()
        if aff is None:
            return "ECPoint(INF)"
        return f"ECPoint(0x{aff[0]:08x}..., 0x{aff[1]:08x}...)"


EC_INF = ECPoint.infinity()
EC_G = ECPoint(BN254_G_AFFINE[0], BN254_G_AFFINE[1], 1)


def hash_to_curve(domain_sep: bytes) -> ECPoint:
    """Nothing-up-my-sleeve try-and-increment hash-to-curve on BN254 G1 (q == 3 mod 4)."""
    q = BN254_Q
    sqrt_exp = (q + 1) // 4
    ctr = 0
    while True:
        h = hashlib.sha256(domain_sep + ctr.to_bytes(4, "big")).digest()
        x = int.from_bytes(h, "big") % q
        rhs = (pow(x, 3, q) + BN254_B) % q
        if pow(rhs, (q - 1) // 2, q) == 1:
            y = pow(rhs, sqrt_exp, q)
            if (y * y) % q == rhs:
                pt = ECPoint(x, y, 1)
                if not pt.is_infinity() and pt.is_on_curve():
                    return pt
        ctr += 1


def multi_scalar_mul(points: Sequence[ECPoint], scalars: Sequence[int]) -> ECPoint:
    """Compute sum(s_i * P_i) via Pippenger's bucket method with 4-bit windows."""
    pairs = [(pt, sc % BN254_R) for pt, sc in zip(points, scalars)]
    pairs = [(pt, k) for pt, k in pairs if k != 0 and not pt.is_infinity()]
    if not pairs:
        return EC_INF
    if len(pairs) <= 3:
        acc = EC_INF
        for pt, k in pairs:
            acc = acc + (k * pt)
        return acc

    w = 4
    mask = (1 << w) - 1
    num_buckets = (1 << w) - 1
    max_bits = max(k.bit_length() for _, k in pairs)
    num_windows = (max_bits + w - 1) // w

    total = EC_INF
    for win in range(num_windows - 1, -1, -1):
        if not total.is_infinity():
            for _ in range(w):
                total = total.double()
        buckets = [EC_INF] * num_buckets
        shift = win * w
        for pt, k in pairs:
            digit = (k >> shift) & mask
            if digit != 0:
                buckets[digit - 1] = buckets[digit - 1] + pt
        running = EC_INF
        window_sum = EC_INF
        for b in range(num_buckets - 1, -1, -1):
            if not buckets[b].is_infinity():
                running = running + buckets[b]
            if not running.is_infinity():
                window_sum = window_sum + running
        total = total + window_sum
    return total


@dataclass
class PedersenSRS:
    """Transparent Structured Reference String with independent curve generators."""

    G: ECPoint
    H: ECPoint
    G_vec: List[ECPoint]

    @classmethod
    def setup(cls, max_degree: int) -> PedersenSRS:
        H = hash_to_curve(b"R1CS-QAP-ZK-SNARK::PEDERSEN_H")
        G_vec = [
            hash_to_curve(f"R1CS-QAP-ZK-SNARK::POLY_G_{i}".encode())
            for i in range(max_degree + 1)
        ]
        return cls(G=EC_G, H=H, G_vec=G_vec)

    def commit_scalar(self, value: int, blinding: int) -> ECPoint:
        return (value % BN254_R) * self.G + (blinding % BN254_R) * self.H

    def commit_poly(self, poly: Polynomial, blinding: int) -> ECPoint:
        coeffs = poly.padded_coeffs(len(self.G_vec))
        return multi_scalar_mul(self.G_vec, coeffs) + (blinding % BN254_R) * self.H


class Transcript:
    """Domain-separated Fiat-Shamir SHA-256 transcript."""

    def __init__(self, label: bytes = b"R1CS-QAP-ZK-SNARK-v1") -> None:
        self._state = hashlib.sha256(label).digest()

    def absorb_bytes(self, tag: bytes, data: bytes) -> None:
        h = hashlib.sha256()
        h.update(self._state)
        h.update(len(tag).to_bytes(4, "big"))
        h.update(tag)
        h.update(len(data).to_bytes(4, "big"))
        h.update(data)
        self._state = h.digest()

    def absorb_scalar(self, tag: bytes, s: int) -> None:
        self.absorb_bytes(tag, (s % BN254_R).to_bytes(32, "big"))

    def absorb_point(self, tag: bytes, pt: ECPoint) -> None:
        self.absorb_bytes(tag, pt.to_bytes())

    def challenge_scalar(self, tag: bytes, avoid: Sequence[int] = ()) -> int:
        ctr = 0
        avoid_set = {a % BN254_R for a in avoid}
        while True:
            h = hashlib.sha256(self._state + tag + ctr.to_bytes(4, "big")).digest()
            val = int.from_bytes(h, "big") % BN254_R
            if val != 0 and val not in avoid_set:
                self._state = h
                return val
            ctr += 1


class LinearCombination:
    """Sparse linear combination of circuit wires: sum(coeff * wire_i)."""

    def __init__(self, terms: Optional[Dict[int, int]] = None, p: int = BN254_R) -> None:
        self.p = p
        self.terms: Dict[int, int] = {}
        if terms:
            for w, c in terms.items():
                cm = c % p
                if cm != 0:
                    self.terms[w] = cm

    @classmethod
    def wire(cls, idx: int, p: int = BN254_R) -> LinearCombination:
        return cls({idx: 1}, p)

    @classmethod
    def const(cls, val: int, p: int = BN254_R) -> LinearCombination:
        return cls({0: val % p}, p)

    def __add__(self, other: Union[LinearCombination, int]) -> LinearCombination:
        other_lc = other if isinstance(other, LinearCombination) else LinearCombination.const(other, self.p)
        out = dict(self.terms)
        for w, c in other_lc.terms.items():
            nv = (out.get(w, 0) + c) % self.p
            if nv == 0:
                out.pop(w, None)
            else:
                out[w] = nv
        return LinearCombination(out, self.p)

    def __radd__(self, other: int) -> LinearCombination:
        return self.__add__(other)

    def __sub__(self, other: Union[LinearCombination, int]) -> LinearCombination:
        other_lc = other if isinstance(other, LinearCombination) else LinearCombination.const(other, self.p)
        return self + other_lc.scale(-1)

    def __rsub__(self, other: int) -> LinearCombination:
        return LinearCombination.const(other, self.p) - self

    def scale(self, c: int) -> LinearCombination:
        cm = c % self.p
        if cm == 0:
            return LinearCombination({}, self.p)
        return LinearCombination({w: (v * cm) % self.p for w, v in self.terms.items()}, self.p)

    def eval_witness(self, witness: Sequence[int]) -> int:
        acc = 0
        for w, c in self.terms.items():
            acc = (acc + c * witness[w]) % self.p
        return acc

    def to_dense(self, num_wires: int) -> List[int]:
        row = [0] * num_wires
        for w, c in self.terms.items():
            row[w] = c
        return row


@dataclass
class R1CS:
    """Rank-1 Constraint System: (L . s) * (R . s) == (O . s) mod p."""

    p: int
    num_wires: int
    public_indices: List[int]
    private_indices: List[int]
    wire_names: List[str]
    L: List[List[int]]
    R: List[List[int]]
    O: List[List[int]]

    @property
    def num_constraints(self) -> int:
        return len(self.L)

    def check_witness(self, witness: Sequence[int]) -> Tuple[bool, Optional[int]]:
        if len(witness) != self.num_wires or (witness[0] % self.p) != 1:
            return False, -1
        p = self.p
        for i in range(self.num_constraints):
            lv = sum(a * b for a, b in zip(self.L[i], witness)) % p
            rv = sum(a * b for a, b in zip(self.R[i], witness)) % p
            ov = sum(a * b for a, b in zip(self.O[i], witness)) % p
            if (lv * rv - ov) % p != 0:
                return False, i
        return True, None

    def digest(self) -> bytes:
        """Canonical cryptographic hash of the circuit's R1CS matrices."""
        h = hashlib.sha256(b"R1CS-DIGEST")
        h.update(self.num_wires.to_bytes(4, "big"))
        h.update(self.num_constraints.to_bytes(4, "big"))
        for idx in self.public_indices:
            h.update(idx.to_bytes(4, "big"))
        for mat in (self.L, self.R, self.O):
            for row in mat:
                for val in row:
                    h.update((val % self.p).to_bytes(32, "big"))
        return h.digest()


class CircuitBuilder:
    """High-level Arithmetic Circuit DSL that compiles to R1CS and computes witnesses."""

    def __init__(self, p: int = BN254_R) -> None:
        self.p = p
        self.wire_names: List[str] = ["ONE"]
        self.public_indices: List[int] = [0]
        self.private_indices: List[int] = []
        self._input_names: Dict[str, int] = {}
        self._constraints: List[Tuple[LinearCombination, LinearCombination, LinearCombination]] = []
        self._evaluators: List[Tuple[int, Callable[[List[int]], int]]] = []

    def _alloc_wire(self, name: str, is_public: bool) -> int:
        idx = len(self.wire_names)
        self.wire_names.append(name)
        if is_public:
            self.public_indices.append(idx)
        else:
            self.private_indices.append(idx)
        return idx

    def public_input(self, name: str) -> LinearCombination:
        idx = self._alloc_wire(name, is_public=True)
        self._input_names[name] = idx
        return LinearCombination.wire(idx, self.p)

    def private_input(self, name: str) -> LinearCombination:
        idx = self._alloc_wire(name, is_public=False)
        self._input_names[name] = idx
        return LinearCombination.wire(idx, self.p)

    def const(self, val: int) -> LinearCombination:
        return LinearCombination.const(val, self.p)

    def mul(self, a: LinearCombination, b: LinearCombination, name: Optional[str] = None) -> LinearCombination:
        """Create a multiplication gate: a * b = out (1 R1CS constraint)."""
        w_idx = self._alloc_wire(name or f"tmp_{len(self.wire_names)}", is_public=False)
        out = LinearCombination.wire(w_idx, self.p)
        self._constraints.append((a, b, out))
        self._evaluators.append(
            (w_idx, lambda wit, a=a, b=b, p=self.p: (a.eval_witness(wit) * b.eval_witness(wit)) % p)
        )
        return out

    def square(self, a: LinearCombination, name: Optional[str] = None) -> LinearCombination:
        return self.mul(a, a, name=name)

    def cube(self, a: LinearCombination, name: Optional[str] = None) -> LinearCombination:
        sq = self.square(a, name=f"{name}_sq" if name else None)
        return self.mul(sq, a, name=name)

    def assert_equal(self, a: LinearCombination, b: LinearCombination) -> None:
        """Enforce a == b via R1CS constraint (a - b) * 1 == 0."""
        self._constraints.append((a - b, self.const(1), self.const(0)))

    def assert_bool(self, bit: LinearCombination) -> None:
        """Enforce bit in {0, 1} via R1CS constraint bit * (1 - bit) == 0."""
        self._constraints.append((bit, self.const(1) - bit, self.const(0)))

    def select(
        self,
        bit: LinearCombination,
        if_zero: LinearCombination,
        if_one: LinearCombination,
        name: Optional[str] = None,
    ) -> LinearCombination:
        """Return if_zero when bit == 0 and if_one when bit == 1 (1 R1CS constraint)."""
        diff = self.mul(bit, if_one - if_zero, name=name)
        return if_zero + diff

    def compute_witness(self, inputs: Dict[str, int]) -> List[int]:
        witness = [0] * len(self.wire_names)
        witness[0] = 1
        for name, idx in self._input_names.items():
            if name not in inputs:
                raise KeyError(f"Missing circuit input '{name}'")
            witness[idx] = inputs[name] % self.p
        for w_idx, fn in self._evaluators:
            witness[w_idx] = fn(witness)
        return witness

    def extract_public_values(self, witness: Sequence[int]) -> Dict[int, int]:
        return {idx: witness[idx] % self.p for idx in self.public_indices}

    def to_r1cs(self) -> R1CS:
        n = len(self.wire_names)
        L = [a.to_dense(n) for a, _, _ in self._constraints]
        R = [b.to_dense(n) for _, b, _ in self._constraints]
        O = [c.to_dense(n) for _, _, c in self._constraints]
        return R1CS(
            p=self.p,
            num_wires=n,
            public_indices=list(self.public_indices),
            private_indices=list(self.private_indices),
            wire_names=list(self.wire_names),
            L=L,
            R=R,
            O=O,
        )


@dataclass
class QAP:
    """Quadratic Arithmetic Program compiled from R1CS over domain D = {1, ..., m}."""

    r1cs: R1CS
    domain: List[int]
    U: List[Polynomial]
    V: List[Polynomial]
    W: List[Polynomial]
    Z: Polynomial
    circuit_digest: bytes

    @property
    def max_poly_degree(self) -> int:
        return len(self.domain)


def r1cs_to_qap(r1cs: R1CS) -> QAP:
    """Compile R1CS matrices (L, R, O) into QAP polynomials (U, V, W, Z) via Lagrange basis."""
    m = r1cs.num_constraints
    assert m >= 1, "R1CS must have at least one constraint"
    domain = list(range(1, m + 1))
    p = r1cs.p

    Z = vanishing_poly(domain, p)
    basis_coeffs: List[List[int]] = []
    for i, xi in enumerate(domain):
        denom = 1
        for j, xj in enumerate(domain):
            if i != j:
                denom = (denom * (xi - xj)) % p
        num = Z.exact_div(Polynomial([(-xi) % p, 1], p))
        basis_coeffs.append(num.scale(pow(denom, -1, p)).padded_coeffs(m))

    def _interp_col(mat: List[List[int]], col: int) -> Polynomial:
        acc = [0] * m
        for i in range(m):
            val = mat[i][col]
            if val != 0:
                bc = basis_coeffs[i]
                for d in range(m):
                    acc[d] = (acc[d] + val * bc[d]) % p
        return Polynomial(acc, p)

    U = [_interp_col(r1cs.L, k) for k in range(r1cs.num_wires)]
    V = [_interp_col(r1cs.R, k) for k in range(r1cs.num_wires)]
    W = [_interp_col(r1cs.O, k) for k in range(r1cs.num_wires)]

    return QAP(r1cs=r1cs, domain=domain, U=U, V=V, W=W, Z=Z, circuit_digest=r1cs.digest())


@dataclass
class ZKProof:
    """Non-interactive zero-knowledge QAP proof."""

    wire_commitments: List[ECPoint]
    C_delta_a: ECPoint
    C_delta_b: ECPoint
    C_delta_c: ECPoint
    C_A: ECPoint
    C_B: ECPoint
    C_C: ECPoint
    C_H: ECPoint
    eval_a: int
    eval_b: int
    eval_c: int
    eval_h: int
    K_wit: ECPoint
    s_wit: int
    C_mask: ECPoint
    y_mask: int
    resp_poly: List[int]
    resp_blind: int


def _rand_scalar() -> int:
    return secrets.randbelow(BN254_R - 1) + 1


def _combine_polys(polys: Sequence[Polynomial], weights: Sequence[int], p: int) -> Polynomial:
    acc = Polynomial([0], p)
    for poly, w in zip(polys, weights):
        if w % p != 0:
            acc = acc + poly.scale(w)
    return acc


def _replay_transcript(
    qap: QAP,
    public_values: Dict[int, int],
    proof: ZKProof,
) -> Tuple[int, int, int]:
    """Reconstruct Fiat-Shamir challenges (z, gamma, e) from circuit digest, public inputs, and proof."""
    r1cs = qap.r1cs
    tr = Transcript()
    tr.absorb_bytes(b"circuit", qap.circuit_digest)
    for idx in r1cs.public_indices:
        tr.absorb_scalar(b"pub", public_values[idx])
    for cw in proof.wire_commitments:
        tr.absorb_point(b"Cw", cw)
    for tag, pt in (
        (b"Cda", proof.C_delta_a),
        (b"Cdb", proof.C_delta_b),
        (b"Cdc", proof.C_delta_c),
        (b"CA", proof.C_A),
        (b"CB", proof.C_B),
        (b"CC", proof.C_C),
        (b"CH", proof.C_H),
    ):
        tr.absorb_point(tag, pt)
    z = tr.challenge_scalar(b"z_eval", avoid=qap.domain)
    gamma = tr.challenge_scalar(b"gamma_batch")
    for tag, sc in (
        (b"a", proof.eval_a),
        (b"b", proof.eval_b),
        (b"c", proof.eval_c),
        (b"h", proof.eval_h),
        (b"ym", proof.y_mask),
    ):
        tr.absorb_scalar(tag, sc)
    tr.absorb_point(b"Kwit", proof.K_wit)
    tr.absorb_point(b"Cmask", proof.C_mask)
    e = tr.challenge_scalar(b"e_sigma")
    return z, gamma, e


def _check_proof_structure(
    qap: QAP,
    srs: PedersenSRS,
    public_values: Dict[int, int],
    proof: ZKProof,
) -> Optional[str]:
    r1cs = qap.r1cs
    p = r1cs.p
    if len(proof.wire_commitments) != len(r1cs.private_indices):
        return "Wire commitment count mismatch"
    if len(proof.resp_poly) != len(srs.G_vec):
        return "Opening polynomial length mismatch"
    if public_values.get(0, 0) % p != 1:
        return "Constant wire 0 must equal 1"
    for idx in r1cs.public_indices:
        if idx not in public_values:
            return f"Missing public wire {idx}"
    all_points = list(proof.wire_commitments) + [
        proof.C_delta_a,
        proof.C_delta_b,
        proof.C_delta_c,
        proof.C_A,
        proof.C_B,
        proof.C_C,
        proof.C_H,
        proof.K_wit,
        proof.C_mask,
    ]
    for pt in all_points:
        if not pt.is_on_curve():
            return "Invalid elliptic curve point in proof"
    return None


def prove(
    qap: QAP,
    srs: PedersenSRS,
    witness: Sequence[int],
    allow_unsatisfied: bool = False,
) -> ZKProof:
    """
    Generate a zero-knowledge proof that the prover knows private witness wires
    satisfying the QAP consistent with the public inputs.
    """
    r1cs = qap.r1cs
    p = r1cs.p

    ok, failed_row = r1cs.check_witness(witness)
    if not ok and not allow_unsatisfied:
        raise ValueError(f"Witness does not satisfy R1CS constraint #{failed_row}")

    A = _combine_polys(qap.U, witness, p)
    B = _combine_polys(qap.V, witness, p)
    C = _combine_polys(qap.W, witness, p)
    P = A * B - C
    H_poly, rem = P.divmod(qap.Z)
    if not rem.is_zero() and not allow_unsatisfied:
        raise ValueError("QAP divisibility failed: Z(x) does not divide A(x)*B(x) - C(x)")

    da = _rand_scalar()
    db = _rand_scalar()
    dc = _rand_scalar()

    A_tilde = A + qap.Z.scale(da)
    B_tilde = B + qap.Z.scale(db)
    C_tilde = C + qap.Z.scale(dc)
    H_tilde = (
        H_poly
        + A.scale(db)
        + B.scale(da)
        + qap.Z.scale((da * db) % p)
        - Polynomial([dc], p)
    )

    wire_blinds: Dict[int, int] = {}
    wire_commitments: List[ECPoint] = []
    for k in r1cs.private_indices:
        rk = _rand_scalar()
        wire_blinds[k] = rk
        wire_commitments.append(srs.commit_scalar(witness[k], rk))

    r_da, r_db, r_dc = _rand_scalar(), _rand_scalar(), _rand_scalar()
    C_delta_a = srs.commit_scalar(da, r_da)
    C_delta_b = srs.commit_scalar(db, r_db)
    C_delta_c = srs.commit_scalar(dc, r_dc)

    rho_A, rho_B, rho_C, rho_H = _rand_scalar(), _rand_scalar(), _rand_scalar(), _rand_scalar()
    C_A = srs.commit_poly(A_tilde, rho_A)
    C_B = srs.commit_poly(B_tilde, rho_B)
    C_C = srs.commit_poly(C_tilde, rho_C)
    C_H = srs.commit_poly(H_tilde, rho_H)

    tr = Transcript()
    tr.absorb_bytes(b"circuit", qap.circuit_digest)
    for idx in r1cs.public_indices:
        tr.absorb_scalar(b"pub", witness[idx])
    for cw in wire_commitments:
        tr.absorb_point(b"Cw", cw)
    for tag, pt in (
        (b"Cda", C_delta_a),
        (b"Cdb", C_delta_b),
        (b"Cdc", C_delta_c),
        (b"CA", C_A),
        (b"CB", C_B),
        (b"CC", C_C),
        (b"CH", C_H),
    ):
        tr.absorb_point(tag, pt)

    z = tr.challenge_scalar(b"z_eval", avoid=qap.domain)
    gamma = tr.challenge_scalar(b"gamma_batch")
    g2 = (gamma * gamma) % p
    g3 = (g2 * gamma) % p

    eval_a = A_tilde.eval(z)
    eval_b = B_tilde.eval(z)
    eval_c = C_tilde.eval(z)
    eval_h = H_tilde.eval(z)

    Z_z = qap.Z.eval(z)
    R_A = (Z_z * r_da) % p
    R_B = (Z_z * r_db) % p
    R_C = (Z_z * r_dc) % p
    for k in r1cs.private_indices:
        rk = wire_blinds[k]
        R_A = (R_A + qap.U[k].eval(z) * rk) % p
        R_B = (R_B + qap.V[k].eval(z) * rk) % p
        R_C = (R_C + qap.W[k].eval(z) * rk) % p
    R_wit = (R_A + gamma * R_B + g2 * R_C) % p
    k_wit = _rand_scalar()
    K_wit = k_wit * srs.H

    deg_len = len(srs.G_vec)
    P_star = A_tilde + B_tilde.scale(gamma) + C_tilde.scale(g2) + H_tilde.scale(g3)
    rho_star = (rho_A + gamma * rho_B + g2 * rho_C + g3 * rho_H) % p

    mask_coeffs = [_rand_scalar() for _ in range(deg_len)]
    mask_poly = Polynomial(mask_coeffs, p)
    rho_mask = _rand_scalar()
    C_mask = srs.commit_poly(mask_poly, rho_mask)
    y_mask = mask_poly.eval(z)

    for tag, sc in (
        (b"a", eval_a),
        (b"b", eval_b),
        (b"c", eval_c),
        (b"h", eval_h),
        (b"ym", y_mask),
    ):
        tr.absorb_scalar(tag, sc)
    tr.absorb_point(b"Kwit", K_wit)
    tr.absorb_point(b"Cmask", C_mask)
    e = tr.challenge_scalar(b"e_sigma")

    s_wit = (k_wit + e * R_wit) % p
    p_star_coeffs = P_star.padded_coeffs(deg_len)
    resp_poly = [(mask_coeffs[j] + e * p_star_coeffs[j]) % p for j in range(deg_len)]
    resp_blind = (rho_mask + e * rho_star) % p

    return ZKProof(
        wire_commitments=wire_commitments,
        C_delta_a=C_delta_a,
        C_delta_b=C_delta_b,
        C_delta_c=C_delta_c,
        C_A=C_A,
        C_B=C_B,
        C_C=C_C,
        C_H=C_H,
        eval_a=eval_a,
        eval_b=eval_b,
        eval_c=eval_c,
        eval_h=eval_h,
        K_wit=K_wit,
        s_wit=s_wit,
        C_mask=C_mask,
        y_mask=y_mask,
        resp_poly=resp_poly,
        resp_blind=resp_blind,
    )


def verify(
    qap: QAP,
    srs: PedersenSRS,
    public_values: Dict[int, int],
    proof: ZKProof,
) -> Tuple[bool, str]:
    """
    Verify a non-interactive zero-knowledge QAP proof against public inputs only.
    Returns (is_valid, reason).
    """
    err = _check_proof_structure(qap, srs, public_values, proof)
    if err is not None:
        return False, err

    r1cs = qap.r1cs
    p = r1cs.p
    z, gamma, e = _replay_transcript(qap, public_values, proof)
    g2 = (gamma * gamma) % p
    g3 = (g2 * gamma) % p

    Z_z = qap.Z.eval(z)
    lhs_qap = (proof.eval_a * proof.eval_b - proof.eval_c) % p
    rhs_qap = (proof.eval_h * Z_z) % p
    if lhs_qap != rhs_qap:
        return False, "QAP divisibility check failed: A(z)*B(z) - C(z) != H(z)*Z(z)"

    a_pub = sum(public_values[k] * qap.U[k].eval(z) for k in r1cs.public_indices) % p
    b_pub = sum(public_values[k] * qap.V[k].eval(z) for k in r1cs.public_indices) % p
    c_pub = sum(public_values[k] * qap.W[k].eval(z) for k in r1cs.public_indices) % p

    u_priv = [qap.U[k].eval(z) for k in r1cs.private_indices]
    v_priv = [qap.V[k].eval(z) for k in r1cs.private_indices]
    w_priv = [qap.W[k].eval(z) for k in r1cs.private_indices]

    batched_wire_scalars = [
        (u_priv[i] + gamma * v_priv[i] + g2 * w_priv[i]) % p
        for i in range(len(r1cs.private_indices))
    ]
    T_priv = multi_scalar_mul(proof.wire_commitments, batched_wire_scalars)
    T_delta = Z_z * (proof.C_delta_a + gamma * proof.C_delta_b + g2 * proof.C_delta_c)
    claimed_priv_eval = (
        (proof.eval_a - a_pub)
        + gamma * (proof.eval_b - b_pub)
        + g2 * (proof.eval_c - c_pub)
    ) % p
    D_wit = (T_priv + T_delta) - claimed_priv_eval * srs.G

    if proof.s_wit * srs.H != proof.K_wit + e * D_wit:
        return False, "Witness-to-QAP consistency Schnorr verification failed"

    C_star = proof.C_A + gamma * proof.C_B + g2 * proof.C_C + g3 * proof.C_H
    y_star = (proof.eval_a + gamma * proof.eval_b + g2 * proof.eval_c + g3 * proof.eval_h) % p

    lhs_comm = multi_scalar_mul(srs.G_vec, proof.resp_poly) + proof.resp_blind * srs.H
    rhs_comm = proof.C_mask + e * C_star
    if lhs_comm != rhs_comm:
        return False, "Polynomial commitment opening verification failed"

    lhs_eval = Polynomial(proof.resp_poly, p).eval(z)
    rhs_eval = (proof.y_mask + e * y_star) % p
    if lhs_eval != rhs_eval:
        return False, "Polynomial evaluation opening verification failed"

    return True, "OK"


def batch_verify(
    items: Sequence[Tuple[QAP, PedersenSRS, Dict[int, int], ZKProof]],
) -> Tuple[bool, str]:
    """
    Verify multiple independent ZKProof instances simultaneously using fresh
    verifier-sampled random linear combination weights over BN254 G1.
    Folds shared SRS generators (G, H, G_vec) across all proofs into one MSM.
    """
    if not items:
        return False, "Empty proof batch"

    ref_srs = max((srs for _, srs, _, _ in items), key=lambda s: len(s.G_vec))
    max_g_len = len(ref_srs.G_vec)
    p = BN254_R

    acc_G = 0
    acc_H = 0
    acc_G_vec = [0] * max_g_len
    extra_points: List[ECPoint] = []
    extra_scalars: List[int] = []

    for idx, (qap, srs, public_values, proof) in enumerate(items):
        if qap.r1cs.p != p:
            return False, f"Proof #{idx}: Unsupported field modulus"
        if srs.G != ref_srs.G or srs.H != ref_srs.H:
            return False, f"Proof #{idx}: Incompatible SRS base generators"
        for d, pt in enumerate(srs.G_vec):
            if pt != ref_srs.G_vec[d]:
                return False, f"Proof #{idx}: Incompatible SRS polynomial basis at index {d}"

        err = _check_proof_structure(qap, srs, public_values, proof)
        if err is not None:
            return False, f"Proof #{idx}: {err}"

        r1cs = qap.r1cs
        z, gamma, e = _replay_transcript(qap, public_values, proof)
        g2 = (gamma * gamma) % p
        g3 = (g2 * gamma) % p

        Z_z = qap.Z.eval(z)
        lhs_qap = (proof.eval_a * proof.eval_b - proof.eval_c) % p
        rhs_qap = (proof.eval_h * Z_z) % p
        if lhs_qap != rhs_qap:
            return False, f"Proof #{idx}: QAP divisibility check failed"

        y_star = (proof.eval_a + gamma * proof.eval_b + g2 * proof.eval_c + g3 * proof.eval_h) % p
        lhs_eval = Polynomial(proof.resp_poly, p).eval(z)
        rhs_eval = (proof.y_mask + e * y_star) % p
        if lhs_eval != rhs_eval:
            return False, f"Proof #{idx}: Polynomial evaluation opening failed"

        lam = _rand_scalar()
        mu = _rand_scalar()

        a_pub = sum(public_values[k] * qap.U[k].eval(z) for k in r1cs.public_indices) % p
        b_pub = sum(public_values[k] * qap.V[k].eval(z) for k in r1cs.public_indices) % p
        c_pub = sum(public_values[k] * qap.W[k].eval(z) for k in r1cs.public_indices) % p
        claimed_priv_eval = (
            (proof.eval_a - a_pub)
            + gamma * (proof.eval_b - b_pub)
            + g2 * (proof.eval_c - c_pub)
        ) % p

        lam_e = (lam * e) % p
        lam_e_Z = (lam_e * Z_z) % p

        acc_G = (acc_G - lam_e * claimed_priv_eval) % p
        acc_H = (acc_H - lam * proof.s_wit + mu * proof.resp_blind) % p

        extra_points.append(proof.K_wit)
        extra_scalars.append(lam)

        for k, cw in zip(r1cs.private_indices, proof.wire_commitments):
            alpha_k = (qap.U[k].eval(z) + gamma * qap.V[k].eval(z) + g2 * qap.W[k].eval(z)) % p
            extra_points.append(cw)
            extra_scalars.append((lam_e * alpha_k) % p)

        extra_points.extend([proof.C_delta_a, proof.C_delta_b, proof.C_delta_c])
        extra_scalars.extend([lam_e_Z, (lam_e_Z * gamma) % p, (lam_e_Z * g2) % p])

        for d, coef in enumerate(proof.resp_poly):
            acc_G_vec[d] = (acc_G_vec[d] + mu * coef) % p

        neg_mu = (-mu) % p
        neg_mu_e = (neg_mu * e) % p
        extra_points.extend([proof.C_mask, proof.C_A, proof.C_B, proof.C_C, proof.C_H])
        extra_scalars.extend([
            neg_mu,
            neg_mu_e,
            (neg_mu_e * gamma) % p,
            (neg_mu_e * g2) % p,
            (neg_mu_e * g3) % p,
        ])

    all_points = [ref_srs.G, ref_srs.H] + ref_srs.G_vec + extra_points
    all_scalars = [acc_G, acc_H] + acc_G_vec + extra_scalars
    combined = multi_scalar_mul(all_points, all_scalars)
    if not combined.is_infinity():
        return False, "Batched elliptic curve linear combination check failed"

    return True, "OK"


def _mimc_feistel_plain(x_l: int, x_r: int, round_consts: Sequence[int], p: int) -> Tuple[int, int]:
    """Reference MiMC-Feistel permutation over F_p: (L, R) -> (R + (L + c_i)^3, L)."""
    l_val, r_val = x_l % p, x_r % p
    for c in round_consts:
        t = (l_val + c) % p
        t3 = pow(t, 3, p)
        l_val, r_val = (r_val + t3) % p, l_val
    return l_val, r_val


def mimc_compress(
    left: int,
    right: int,
    round_consts: Sequence[int],
    p: int = BN254_R,
) -> int:
    """2-to-1 MiMC-Feistel compression with Davies-Meyer feed-forward over F_p."""
    l_out, _ = _mimc_feistel_plain(left, right, round_consts, p)
    return (l_out + left + right) % p


def mimc_compress_circuit(
    cb: CircuitBuilder,
    left: LinearCombination,
    right: LinearCombination,
    round_consts: Sequence[int],
    prefix: str,
) -> LinearCombination:
    """R1CS gadget matching mimc_compress(left, right, round_consts, p)."""
    cur_l, cur_r = left, right
    for i, rc in enumerate(round_consts):
        t_cube = cb.cube(cur_l + rc, name=f"{prefix}_r{i}_cube")
        cur_l, cur_r = cur_r + t_cube, cur_l
    return cur_l + left + right


class MerkleTree:
    """Fixed-depth binary Merkle tree using MiMC-Feistel 2-to-1 compression."""

    def __init__(
        self,
        leaves: Sequence[int],
        round_consts: Sequence[int],
        p: int = BN254_R,
    ) -> None:
        n = len(leaves)
        if n < 2 or (n & (n - 1)) != 0:
            raise ValueError("Merkle tree leaf count must be a power of 2 >= 2")
        self.p = p
        self.round_consts = list(round_consts)
        self.depth = n.bit_length() - 1
        self.levels: List[List[int]] = [[x % p for x in leaves]]
        cur = self.levels[0]
        while len(cur) > 1:
            nxt = [
                mimc_compress(cur[i], cur[i + 1], self.round_consts, p)
                for i in range(0, len(cur), 2)
            ]
            self.levels.append(nxt)
            cur = nxt

    @property
    def root(self) -> int:
        return self.levels[-1][0]

    def auth_path(self, index: int) -> Tuple[List[int], List[int]]:
        """Return (siblings, path_bits) for leaf at index (bit=0: left child, bit=1: right child)."""
        if not (0 <= index < len(self.levels[0])):
            raise IndexError("Leaf index out of range")
        siblings: List[int] = []
        path_bits: List[int] = []
        idx = index
        for lvl in range(self.depth):
            path_bits.append(idx & 1)
            siblings.append(self.levels[lvl][idx ^ 1])
            idx >>= 1
        return siblings, path_bits


def build_merkle_membership_circuit(
    depth: int,
    round_consts: Sequence[int],
    p: int = BN254_R,
) -> CircuitBuilder:
    """
    Build an R1CS circuit proving knowledge of a secret leaf, authentication path,
    and path direction bits that hash to a public Merkle root.
    """
    cb = CircuitBuilder(p)
    root_pub = cb.public_input("root")
    cur = cb.private_input("leaf")
    for lvl in range(depth):
        sib = cb.private_input(f"sib_{lvl}")
        bit = cb.private_input(f"bit_{lvl}")
        cb.assert_bool(bit)
        left = cb.select(bit, cur, sib, name=f"lvl{lvl}_left")
        right = cur + sib - left
        cur = mimc_compress_circuit(cb, left, right, round_consts, prefix=f"lvl{lvl}")
    cb.assert_equal(cur, root_pub)
    return cb


def merkle_witness_inputs(
    leaf: int,
    siblings: Sequence[int],
    path_bits: Sequence[int],
    root: int,
) -> Dict[str, int]:
    inputs: Dict[str, int] = {"leaf": leaf, "root": root}
    for lvl, (sib, bit) in enumerate(zip(siblings, path_bits)):
        inputs[f"sib_{lvl}"] = sib
        inputs[f"bit_{lvl}"] = bit
    return inputs


def run_verification_suite() -> None:
    t0 = time.perf_counter()
    print("R1CS-to-QAP Zero-Knowledge Proof (SNARK-Style) Verification Suite")

    print("\n[1] Prime Field F_r, Polynomial Ring F_r[x], & BN254 Elliptic Curve Checks")
    assert is_probable_prime(BN254_Q), "BN254 base field q must be prime"
    assert is_probable_prime(BN254_R), "BN254 scalar field r must be prime"

    fa = FieldElement(1234567890123456789, BN254_R)
    fb = FieldElement(9876543210987654321, BN254_R)
    assert (fa / fb) * fb == fa
    assert (fa ** 5) * (fa ** -5) == FieldElement(1, BN254_R)

    pts = [(1, 7), (2, 19), (3, 39), (4, 67)]
    poly = lagrange_interpolate(pts, BN254_R)
    for x_i, y_i in pts:
        assert poly.eval(x_i) == y_i
    z_poly = vanishing_poly([1, 2, 3], BN254_R)
    prod = poly * z_poly
    assert prod.exact_div(z_poly) == poly

    srs_check = PedersenSRS.setup(max_degree=16)
    assert EC_G.is_on_curve() and (BN254_R * EC_G).is_infinity()
    assert srs_check.H.is_on_curve() and (BN254_R * srs_check.H).is_infinity()
    assert srs_check.H != EC_G
    assert (17 * EC_G + 25 * EC_G) == (42 * EC_G)
    assert (42 * EC_G - 17 * EC_G) == (25 * EC_G)

    msm_scalars = [_rand_scalar() for _ in range(8)]
    msm_pts = srs_check.G_vec[:8]
    naive_msm = EC_INF
    for pt, sc in zip(msm_pts, msm_scalars):
        naive_msm = naive_msm + (sc * pt)
    assert multi_scalar_mul(msm_pts, msm_scalars) == naive_msm
    print("  PASS  BN254 q (254-bit prime), r (254-bit prime), r*G == INF, r*H == INF, H != G")
    print("  PASS  F_r field laws, Lagrange interpolation, exact division, Jacobian EC & Pippenger MSM")

    print("\n[2] Circuit 1: Cubic Equation (x^3 + x + 5 == 35, private witness x = 3)")
    cb1 = CircuitBuilder()
    y_pub = cb1.public_input("y")
    x_priv = cb1.private_input("x")
    x3 = cb1.cube(x_priv, name="x3")
    cb1.assert_equal(x3 + x_priv + 5, y_pub)

    r1cs1 = cb1.to_r1cs()
    qap1 = r1cs_to_qap(r1cs1)
    srs1 = PedersenSRS.setup(qap1.max_poly_degree)
    wit1 = cb1.compute_witness({"x": 3, "y": 35})
    pub1 = cb1.extract_public_values(wit1)

    t_p = time.perf_counter()
    proof1 = prove(qap1, srs1, wit1)
    t_prove = (time.perf_counter() - t_p) * 1000
    t_v = time.perf_counter()
    ok1, msg1 = verify(qap1, srs1, pub1, proof1)
    t_ver = (time.perf_counter() - t_v) * 1000
    assert ok1, f"Cubic proof failed verification: {msg1}"
    print(
        f"  PASS  R1CS: {r1cs1.num_constraints} constraints, {r1cs1.num_wires} wires | "
        f"prove={t_prove:.1f}ms, verify={t_ver:.1f}ms | valid={ok1}"
    )

    print("\n[3] Circuit 2a: Semiprime Factorization & Quadratic Relation (p*q == N, p^2 + q == S)")
    cb2 = CircuitBuilder()
    N_pub = cb2.public_input("N")
    S_pub = cb2.public_input("S")
    p_priv = cb2.private_input("p")
    q_priv = cb2.private_input("q")
    pq = cb2.mul(p_priv, q_priv, name="pq")
    cb2.assert_equal(pq, N_pub)
    p_sq = cb2.square(p_priv, name="p_sq")
    cb2.assert_equal(p_sq + q_priv, S_pub)

    r1cs2 = cb2.to_r1cs()
    qap2 = r1cs_to_qap(r1cs2)
    srs2 = PedersenSRS.setup(qap2.max_poly_degree)
    wit2 = cb2.compute_witness({"p": 1009, "q": 2017, "N": 1009 * 2017, "S": 1009 ** 2 + 2017})
    pub2 = cb2.extract_public_values(wit2)
    proof2 = prove(qap2, srs2, wit2)
    ok2, msg2 = verify(qap2, srs2, pub2, proof2)
    assert ok2, f"Factorization proof failed: {msg2}"
    print(
        f"  PASS  N=2035153 factorization proven in ZK "
        f"({r1cs2.num_constraints} constraints, {r1cs2.num_wires} wires) -> valid={ok2}"
    )

    print("\n[4] Circuit 2b: 5-Round MiMC-Feistel Hash Preimage Circuit")
    round_consts = [
        int.from_bytes(hashlib.sha256(f"MiMC-RC-{i}".encode()).digest(), "big") % BN254_R
        for i in range(5)
    ]
    secret_l, secret_r = 3141592653589793, 2718281828459045
    digest_l, digest_r = _mimc_feistel_plain(secret_l, secret_r, round_consts, BN254_R)

    cb3 = CircuitBuilder()
    out_l_pub = cb3.public_input("digest_l")
    out_r_pub = cb3.public_input("digest_r")
    cur_l = cb3.private_input("preimage_l")
    cur_r = cb3.private_input("preimage_r")
    for i, rc in enumerate(round_consts):
        t_cube = cb3.cube(cur_l + rc, name=f"r{i}_cube")
        cur_l, cur_r = cur_r + t_cube, cur_l
    cb3.assert_equal(cur_l, out_l_pub)
    cb3.assert_equal(cur_r, out_r_pub)

    r1cs3 = cb3.to_r1cs()
    qap3 = r1cs_to_qap(r1cs3)
    srs3 = PedersenSRS.setup(qap3.max_poly_degree)
    wit3 = cb3.compute_witness({
        "preimage_l": secret_l,
        "preimage_r": secret_r,
        "digest_l": digest_l,
        "digest_r": digest_r,
    })
    pub3 = cb3.extract_public_values(wit3)
    t_p3 = time.perf_counter()
    proof3 = prove(qap3, srs3, wit3)
    t_prove3 = (time.perf_counter() - t_p3) * 1000
    t_v3 = time.perf_counter()
    ok3, msg3 = verify(qap3, srs3, pub3, proof3)
    t_ver3 = (time.perf_counter() - t_v3) * 1000
    assert ok3, f"MiMC-Feistel proof failed: {msg3}"
    print(
        f"  PASS  5-round MiMC-Feistel preimage proven in ZK "
        f"({r1cs3.num_constraints} constraints, {r1cs3.num_wires} wires, "
        f"prove={t_prove3:.1f}ms, verify={t_ver3:.1f}ms) -> valid={ok3}"
    )

    print("\n[5] Circuit 3: Zero-Knowledge Binary Merkle Tree Membership (depth 3, 8 leaves)")
    merkle_leaves = [
        int.from_bytes(hashlib.sha256(f"leaf-{i}".encode()).digest(), "big") % BN254_R
        for i in range(8)
    ]
    tree = MerkleTree(merkle_leaves, round_consts, BN254_R)
    cb_m = build_merkle_membership_circuit(depth=3, round_consts=round_consts, p=BN254_R)
    r1cs_m = cb_m.to_r1cs()
    qap_m = r1cs_to_qap(r1cs_m)
    srs_m = PedersenSRS.setup(qap_m.max_poly_degree)

    leaf_idx = 5
    sibs5, bits5 = tree.auth_path(leaf_idx)
    wit_m = cb_m.compute_witness(merkle_witness_inputs(merkle_leaves[leaf_idx], sibs5, bits5, tree.root))
    pub_m = cb_m.extract_public_values(wit_m)
    t_pm = time.perf_counter()
    proof_m = prove(qap_m, srs_m, wit_m)
    t_prove_m = (time.perf_counter() - t_pm) * 1000
    t_vm = time.perf_counter()
    ok_m, msg_m = verify(qap_m, srs_m, pub_m, proof_m)
    t_ver_m = (time.perf_counter() - t_vm) * 1000
    assert ok_m, f"Merkle membership proof failed: {msg_m}"
    print(
        f"  PASS  leaf #{leaf_idx} membership proven in ZK "
        f"({r1cs_m.num_constraints} constraints, {r1cs_m.num_wires} wires, "
        f"prove={t_prove_m:.1f}ms, verify={t_ver_m:.1f}ms) -> valid={ok_m}"
    )

    bad_leaf_wit = cb_m.compute_witness(
        merkle_witness_inputs((merkle_leaves[leaf_idx] + 1) % BN254_R, sibs5, bits5, tree.root)
    )
    try:
        prove(qap_m, srs_m, bad_leaf_wit)
        raise AssertionError("Honest prover must reject tampered leaf")
    except ValueError:
        pass
    ok_bl, msg_bl = verify(qap_m, srs_m, pub_m, prove(qap_m, srs_m, bad_leaf_wit, allow_unsatisfied=True))
    assert not ok_bl
    print(f"  PASS  rejected tampered Merkle leaf: {msg_bl}")

    bad_sibs = list(sibs5)
    bad_sibs[1] = (bad_sibs[1] + 1) % BN254_R
    bad_sib_wit = cb_m.compute_witness(
        merkle_witness_inputs(merkle_leaves[leaf_idx], bad_sibs, bits5, tree.root)
    )
    try:
        prove(qap_m, srs_m, bad_sib_wit)
        raise AssertionError("Honest prover must reject tampered sibling")
    except ValueError:
        pass
    ok_bs, msg_bs = verify(qap_m, srs_m, pub_m, prove(qap_m, srs_m, bad_sib_wit, allow_unsatisfied=True))
    assert not ok_bs
    print(f"  PASS  rejected tampered Merkle sibling: {msg_bs}")

    bad_root_pub = dict(pub_m)
    bad_root_pub[1] = (tree.root + 1) % BN254_R
    ok_br, msg_br = verify(qap_m, srs_m, bad_root_pub, proof_m)
    assert not ok_br
    print(f"  PASS  rejected tampered Merkle root: {msg_br}")

    bad_bits = list(bits5)
    bad_bits[0] = 2
    bad_bit_wit = cb_m.compute_witness(
        merkle_witness_inputs(merkle_leaves[leaf_idx], sibs5, bad_bits, tree.root)
    )
    ok_bb, msg_bb = verify(qap_m, srs_m, pub_m, prove(qap_m, srs_m, bad_bit_wit, allow_unsatisfied=True))
    assert not ok_bb
    print(f"  PASS  rejected non-binary Merkle path selector: {msg_bb}")

    print("\n[6] Randomized Batch Verification (batch_verify via Random Linear Combination)")
    merkle_batch: List[Tuple[QAP, PedersenSRS, Dict[int, int], ZKProof]] = []
    for idx in (0, 2, 5, 7):
        sibs_i, bits_i = tree.auth_path(idx)
        wit_i = cb_m.compute_witness(merkle_witness_inputs(merkle_leaves[idx], sibs_i, bits_i, tree.root))
        pub_i = cb_m.extract_public_values(wit_i)
        merkle_batch.append((qap_m, srs_m, pub_i, prove(qap_m, srs_m, wit_i)))

    t_ind = time.perf_counter()
    for q_i, s_i, p_i, pr_i in merkle_batch:
        ok_i, _ = verify(q_i, s_i, p_i, pr_i)
        assert ok_i
    t_ind_ms = (time.perf_counter() - t_ind) * 1000

    t_bv = time.perf_counter()
    ok_bm, msg_bm = batch_verify(merkle_batch)
    t_bv_ms = (time.perf_counter() - t_bv) * 1000
    assert ok_bm, f"Homogeneous batch_verify failed: {msg_bm}"
    print(
        f"  PASS  4 Merkle proofs batch_verify={t_bv_ms:.1f}ms vs individual={t_ind_ms:.1f}ms "
        f"({t_ind_ms / t_bv_ms:.2f}x speedup) -> valid={ok_bm}"
    )

    mixed_batch = [
        (qap1, srs1, pub1, proof1),
        (qap2, srs2, pub2, proof2),
        (qap3, srs3, pub3, proof3),
        (qap_m, srs_m, pub_m, proof_m),
    ]
    ok_mix, msg_mix = batch_verify(mixed_batch)
    assert ok_mix, f"Heterogeneous batch_verify failed: {msg_mix}"
    print(f"  PASS  4 heterogeneous circuits verified in one batch_verify call -> valid={ok_mix}")

    corrupt_swit = ZKProof(**{**merkle_batch[2][3].__dict__, "s_wit": (merkle_batch[2][3].s_wit + 1) % BN254_R})
    bad_batch_swit = list(merkle_batch)
    bad_batch_swit[2] = (qap_m, srs_m, merkle_batch[2][2], corrupt_swit)
    ok_bsw, msg_bsw = batch_verify(bad_batch_swit)
    assert not ok_bsw and "linear combination" in msg_bsw
    print(f"  PASS  batch_verify rejected corrupted s_wit in proof #2: {msg_bsw}")

    corrupt_rb = ZKProof(**{**merkle_batch[1][3].__dict__, "resp_blind": (merkle_batch[1][3].resp_blind + 1) % BN254_R})
    bad_batch_rb = list(merkle_batch)
    bad_batch_rb[1] = (qap_m, srs_m, merkle_batch[1][2], corrupt_rb)
    ok_brb, msg_brb = batch_verify(bad_batch_rb)
    assert not ok_brb and "linear combination" in msg_brb
    print(f"  PASS  batch_verify rejected corrupted resp_blind in proof #1: {msg_brb}")

    corrupt_ch = ZKProof(**{**merkle_batch[3][3].__dict__, "C_H": merkle_batch[3][3].C_H + EC_G})
    bad_batch_ch = list(merkle_batch)
    bad_batch_ch[3] = (qap_m, srs_m, merkle_batch[3][2], corrupt_ch)
    ok_bch, msg_bch = batch_verify(bad_batch_ch)
    assert not ok_bch
    print(f"  PASS  batch_verify rejected corrupted C_H in proof #3: {msg_bch}")

    print("\n[7] Soundness Verification (Forged Witness, Quotient, Commitment, Evaluation)")
    bad_wit = cb1.compute_witness({"x": 4, "y": 35})
    try:
        prove(qap1, srs1, bad_wit)
        raise AssertionError("Honest prover should reject unsatisfied witness")
    except ValueError as err:
        print(f"  PASS  honest prover rejected wrong witness: {err}")

    forged_wit_proof = prove(qap1, srs1, bad_wit, allow_unsatisfied=True)
    ok_fw, msg_fw = verify(qap1, srs1, pub1, forged_wit_proof)
    assert not ok_fw, "Verifier must reject forged proof from wrong witness"
    print(f"  PASS  verifier rejected cheating prover (wrong witness x=4): {msg_fw}")

    tampered_h = ZKProof(**{**proof1.__dict__, "eval_h": (proof1.eval_h + 1) % BN254_R})
    ok_th, msg_th = verify(qap1, srs1, pub1, tampered_h)
    assert not ok_th
    print(f"  PASS  verifier rejected tampered QAP quotient h: {msg_th}")

    tampered_CH = ZKProof(**{**proof1.__dict__, "C_H": proof1.C_H + EC_G})
    ok_tCH, msg_tCH = verify(qap1, srs1, pub1, tampered_CH)
    assert not ok_tCH
    print(f"  PASS  verifier rejected tampered quotient commitment C_H: {msg_tCH}")

    tampered_a = ZKProof(**{**proof1.__dict__, "eval_a": (proof1.eval_a + 1) % BN254_R})
    ok_ta, msg_ta = verify(qap1, srs1, pub1, tampered_a)
    assert not ok_ta
    print(f"  PASS  verifier rejected tampered evaluation a: {msg_ta}")

    bad_wcomms = list(proof1.wire_commitments)
    bad_wcomms[0] = bad_wcomms[0] + EC_G
    tampered_cw = ZKProof(**{**proof1.__dict__, "wire_commitments": bad_wcomms})
    ok_tcw, msg_tcw = verify(qap1, srs1, pub1, tampered_cw)
    assert not ok_tcw
    print(f"  PASS  verifier rejected tampered wire commitment C_w: {msg_tcw}")

    bad_pub = dict(pub1)
    bad_pub[1] = 36
    ok_pub, msg_pub = verify(qap1, srs1, bad_pub, proof1)
    assert not ok_pub
    print(f"  PASS  verifier rejected mismatched public output y=36: {msg_pub}")

    z1, _, _ = _replay_transcript(qap1, pub1, proof1)
    fake_a = (proof1.eval_a + 1) % BN254_R
    fake_h = ((fake_a * proof1.eval_b - proof1.eval_c) * pow(qap1.Z.eval(z1), -1, BN254_R)) % BN254_R
    forged_eval = ZKProof(**{**proof1.__dict__, "eval_a": fake_a, "eval_h": fake_h})
    ok_fe, msg_fe = verify(qap1, srs1, pub1, forged_eval)
    assert not ok_fe and "Schnorr" in msg_fe
    print(f"  PASS  verifier rejected forged consistent (a, h) pair: {msg_fe}")

    tampered_swit = ZKProof(**{**proof1.__dict__, "s_wit": (proof1.s_wit + 1) % BN254_R})
    ok_sw, msg_sw = verify(qap1, srs1, pub1, tampered_swit)
    assert not ok_sw and "Schnorr" in msg_sw
    print(f"  PASS  verifier rejected tampered Schnorr response s_wit: {msg_sw}")

    bad_rpoly = list(proof1.resp_poly)
    bad_rpoly[0] = (bad_rpoly[0] + 1) % BN254_R
    tampered_rp = ZKProof(**{**proof1.__dict__, "resp_poly": bad_rpoly})
    ok_rp, msg_rp = verify(qap1, srs1, pub1, tampered_rp)
    assert not ok_rp and "commitment opening" in msg_rp
    print(f"  PASS  verifier rejected tampered opening polynomial resp_poly: {msg_rp}")

    print("\n[8] Zero-Knowledge Randomized Blinding Verification")
    proof_zk_1 = prove(qap1, srs1, wit1)
    proof_zk_2 = prove(qap1, srs1, wit1)
    ok_z1, _ = verify(qap1, srs1, pub1, proof_zk_1)
    ok_z2, _ = verify(qap1, srs1, pub1, proof_zk_2)
    assert ok_z1 and ok_z2
    assert proof_zk_1.C_A != proof_zk_2.C_A
    assert proof_zk_1.C_B != proof_zk_2.C_B
    assert proof_zk_1.C_C != proof_zk_2.C_C
    assert proof_zk_1.C_H != proof_zk_2.C_H
    assert proof_zk_1.wire_commitments != proof_zk_2.wire_commitments
    assert proof_zk_1.eval_a != proof_zk_2.eval_a
    assert proof_zk_1.eval_b != proof_zk_2.eval_b
    assert proof_zk_1.eval_c != proof_zk_2.eval_c
    assert proof_zk_1.eval_h != proof_zk_2.eval_h
    assert proof_zk_1.resp_poly != proof_zk_2.resp_poly
    print(
        f"  PASS  two independent proofs for same witness (x=3) both verify,\n"
        f"        yet all commitments, blinded evaluations, and opening responses differ\n"
        f"        (eval_a_1=0x{proof_zk_1.eval_a:012x}... vs eval_a_2=0x{proof_zk_2.eval_a:012x}...)"
    )

    elapsed = time.perf_counter() - t0
    print(f"\nALL 8 VERIFICATION SUITES PASSED in {elapsed:.2f}s")


if __name__ == "__main__":
    run_verification_suite()
