# R1CS-to-QAP Zero-Knowledge Proof System (SNARK-Style)

A complete, zero-dependency pure-Python R1CS-to-QAP Zero-Knowledge Proof system built over the 254-bit prime-order BN254 (`alt_bn128` $G_1$) elliptic curve, prime finite field $\mathbb{F}_r$, and polynomial ring $\mathbb{F}_r[x]$.

## Architecture & Cryptographic Protocol

1. **Prime Finite Field $\mathbb{F}_r$ & Polynomial Ring $\mathbb{F}_r[x]$**
   - `FieldElement` implements full prime-field arithmetic (`+`, `-`, `*`, `/`, `**`, `inv()`) with Miller-Rabin primality verification of both BN254 base prime $q$ and subgroup order $r$.
   - `Polynomial` implements addition, subtraction, multiplication, Horner evaluation, Euclidean `divmod`, exact division (`exact_div`), vanishing polynomial $Z(x) = \prod_{j=1}^m (x - j)$, and Lagrange interpolation.

2. **Real Prime-Order Elliptic Curve Group (`BN254` $G_1$)**
   - Short Weierstrass curve $y^2 = x^3 + 3 \pmod q$ ($q, r$ are 254-bit primes, cofactor $1$) with Jacobian projective coordinates (`ECPoint`) and $a=0$ specialized doubling/addition.
   - Transparent nothing-up-my-sleeve `hash_to_curve` generates independent blinding generator $H$ and polynomial commitment basis $G_0, \dots, G_d$ with unknown discrete logarithms.

3. **Arithmetic Circuit Builder $\to$ R1CS $\to$ QAP Compiler**
   - `CircuitBuilder` provides `public_input`, `private_input`, `const`, zero-cost `LinearCombination` additions/scaling, multiplication gates (`mul`, `square`, `cube`), `assert_equal`, automatic witness synthesis, and R1CS satisfaction verification.
   - `r1cs_to_qap` interpolates columns of $(L, R, O)$ over domain $D = \{1, \dots, m\}$ into QAP polynomials $(U_k, V_k, W_k)$ and vanishing polynomial $Z(x)$.

4. **Zero-Knowledge Prover & Fiat-Shamir Non-Interactive Verifier**
   - **QAP Blinding**: shifts $A, B, C$ by random multiples of $Z(x)$ ($\tilde{A} = A + \delta_a Z$, $\tilde{B} = B + \delta_b Z$, $\tilde{C} = C + \delta_c Z$) and adjusts $\tilde{H}$ so $\tilde{A}\tilde{B} - \tilde{C} = \tilde{H} Z$ holds identically while hiding witness evaluations at random $z \notin D$.
   - **Pedersen Commitments & Fiat-Shamir Transcript**: commits to private witness wires, blinding scalars, and $(\tilde{A}, \tilde{B}, \tilde{C}, \tilde{H})$, then derives challenges $(z, \gamma, e)$ via domain-separated SHA-256 `Transcript`.
   - **Three Load-Bearing Verifier Checks**:
     1. **Schwartz-Zippel QAP Divisibility**: $\tilde{A}(z)\tilde{B}(z) - \tilde{C}(z) \equiv \tilde{H}(z) Z(z) \pmod r$.
     2. **Witness-to-QAP Consistency & Public Input Binding**: batched Schnorr proof tying $(\tilde{A}(z), \tilde{B}(z), \tilde{C}(z))$ to the committed private wires and exact public inputs.
     3. **Batched Zero-Knowledge Polynomial Opening**: Sigma protocol opening $\tilde{A} + \gamma \tilde{B} + \gamma^2 \tilde{C} + \gamma^3 \tilde{H}$ at $z$ without revealing polynomial coefficients.

## Running the Verification Suite

```bash
python3 zk_snark.py
```

### Verified Output

```text
============================================================================
R1CS-to-QAP Zero-Knowledge Proof (SNARK-Style) Verification Suite
============================================================================

[1] Prime Field F_r, Polynomial Ring F_r[x], & BN254 Elliptic Curve Checks
  PASS  BN254 q (254-bit prime), r (254-bit prime), r*G == INF, r*H == INF, H != G
  PASS  F_r field laws, Lagrange interpolation, exact division, Jacobian EC ops

[2] Circuit 1: Cubic Equation (x^3 + x + 5 == 35, private witness x = 3)
  PASS  R1CS: 3 constraints, 5 wires | prove=61.3ms, verify=30.4ms | valid=True

[3] Circuit 2a: Semiprime Factorization & Quadratic Relation (p*q == N, p^2 + q == S)
  PASS  N=2035153 factorization proven in ZK (4 constraints, 7 wires) -> valid=True

[4] Circuit 2b: 5-Round MiMC-Feistel Hash Preimage Circuit
  PASS  5-round MiMC-Feistel preimage proven in ZK (12 constraints, 15 wires, prove=211.7ms, verify=75.7ms) -> valid=True

[5] Soundness Verification (Forged Witness, Quotient, Commitment, Evaluation)
  PASS  honest prover rejected wrong witness: Witness does not satisfy R1CS constraint #2
  PASS  verifier rejected cheating prover (wrong witness x=4): QAP divisibility check failed: A(z)*B(z) - C(z) != H(z)*Z(z)
  PASS  verifier rejected tampered QAP quotient h: QAP divisibility check failed: A(z)*B(z) - C(z) != H(z)*Z(z)
  PASS  verifier rejected tampered quotient commitment C_H: QAP divisibility check failed: A(z)*B(z) - C(z) != H(z)*Z(z)
  PASS  verifier rejected tampered evaluation a: QAP divisibility check failed: A(z)*B(z) - C(z) != H(z)*Z(z)
  PASS  verifier rejected tampered wire commitment C_w: QAP divisibility check failed: A(z)*B(z) - C(z) != H(z)*Z(z)
  PASS  verifier rejected mismatched public output y=36: QAP divisibility check failed: A(z)*B(z) - C(z) != H(z)*Z(z)
  PASS  verifier rejected forged consistent (a, h) pair: Witness-to-QAP consistency Schnorr verification failed
  PASS  verifier rejected tampered Schnorr response s_wit: Witness-to-QAP consistency Schnorr verification failed
  PASS  verifier rejected tampered opening polynomial resp_poly: Polynomial commitment opening verification failed

[6] Zero-Knowledge Randomized Blinding Verification
  PASS  two independent proofs for same witness (x=3) both verify,
        yet all commitments, blinded evaluations, and opening responses differ
        (eval_a_1=0x219b3e6a08a4ef702162b9a5ab3aa8d00b5a654746deb12a93e38ff04ffc3f13... vs eval_a_2=0x2ca41feeb1acd34c0b52c2bab08d91c7d453af7ae66689e73a27c0a34e14945...)

============================================================================
ALL 6 VERIFICATION SUITES PASSED in 0.93s
============================================================================
```
