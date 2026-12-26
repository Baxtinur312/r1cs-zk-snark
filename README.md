# R1CS-to-QAP Zero-Knowledge Proof System (SNARK-Style)

A zero-dependency pure-Python R1CS-to-QAP Zero-Knowledge Proof system over the 254-bit prime-order BN254 (`alt_bn128` G1) elliptic curve, with a prime field F_r, a polynomial ring F_r[x], Pedersen commitments, a Fiat-Shamir transcript, a depth-3 Merkle membership circuit, and randomized batch verification.

## Architecture

1. **Field and polynomial ring**: `FieldElement` implements full prime-field arithmetic with Miller-Rabin checks of the BN254 base prime q and subgroup order r. `Polynomial` implements Horner evaluation, Euclidean `divmod`, `exact_div`, vanishing polynomials, and Lagrange interpolation.
2. **Elliptic curve group**: `ECPoint` is a Jacobian-coordinate point on y^2 = x^3 + 3 with cofactor 1. `multi_scalar_mul` uses Pippenger's bucket method. `hash_to_curve` derives the blinding generator H and the commitment basis G_0..G_d with unknown discrete logarithms.
3. **Circuit compiler**: `CircuitBuilder` offers `public_input`, `private_input`, `mul`, `cube`, `assert_equal`, `assert_bool`, and `select`, then compiles to R1CS and to a QAP (U, V, W, Z) over domain {1..m}.
4. **Zero-knowledge prover and verifier**: A, B, C are blinded by random multiples of Z(x) so that A*B - C = H*Z holds identically. The verifier runs three checks: Schwartz-Zippel QAP divisibility at a Fiat-Shamir point z, a Schnorr proof tying the evaluations to committed private wires and exact public inputs, and a batched zero-knowledge polynomial commitment opening.
5. **Merkle membership**: `build_merkle_membership_circuit` proves knowledge of a secret leaf, siblings, and boolean path bits hashing to a public root. Every level uses a 5-round MiMC-Feistel compression with Davies-Meyer feed-forward, a bit-selected ordering gadget, and a booleanity constraint. A 3-level tree over 8 leaves compiles to 37 constraints.
6. **Batch verification**: `batch_verify` accepts any mix of circuits that share one SRS. It replays each transcript, checks each QAP identity and evaluation opening, then folds every Schnorr and commitment-opening equation of every proof into a single multi-scalar multiplication using fresh random weights. The result must be the point at infinity.

## Running the Verification Suite

```bash
python3 zk_snark.py
```

## Verified Output

```text
R1CS-to-QAP Zero-Knowledge Proof (SNARK-Style) Verification Suite

[1] Prime Field F_r, Polynomial Ring F_r[x], & BN254 Elliptic Curve Checks
  PASS  BN254 q (254-bit prime), r (254-bit prime), r*G == INF, r*H == INF, H != G
  PASS  F_r field laws, Lagrange interpolation, exact division, Jacobian EC & Pippenger MSM

[2] Circuit 1: Cubic Equation (x^3 + x + 5 == 35, private witness x = 3)
  PASS  R1CS: 3 constraints, 5 wires | prove=77.0ms, verify=39.3ms | valid=True

[3] Circuit 2a: Semiprime Factorization & Quadratic Relation (p*q == N, p^2 + q == S)
  PASS  N=2035153 factorization proven in ZK (4 constraints, 7 wires) -> valid=True

[4] Circuit 2b: 5-Round MiMC-Feistel Hash Preimage Circuit
  PASS  5-round MiMC-Feistel preimage proven in ZK (12 constraints, 15 wires, prove=111.3ms, verify=40.8ms) -> valid=True

[5] Circuit 3: Zero-Knowledge Binary Merkle Tree Membership (depth 3, 8 leaves)
  PASS  leaf #5 membership proven in ZK (37 constraints, 42 wires, prove=249.7ms, verify=78.0ms) -> valid=True
  PASS  rejected tampered Merkle leaf: QAP divisibility check failed: A(z)*B(z) - C(z) != H(z)*Z(z)
  PASS  rejected tampered Merkle sibling: QAP divisibility check failed: A(z)*B(z) - C(z) != H(z)*Z(z)
  PASS  rejected tampered Merkle root: QAP divisibility check failed: A(z)*B(z) - C(z) != H(z)*Z(z)
  PASS  rejected non-binary Merkle path selector: QAP divisibility check failed: A(z)*B(z) - C(z) != H(z)*Z(z)

[6] Randomized Batch Verification (batch_verify via Random Linear Combination)
  PASS  4 Merkle proofs batch_verify=128.4ms vs individual=290.5ms (2.26x speedup) -> valid=True
  PASS  4 heterogeneous circuits verified in one batch_verify call -> valid=True
  PASS  batch_verify rejected corrupted s_wit in proof #2: Batched elliptic curve linear combination check failed
  PASS  batch_verify rejected corrupted resp_blind in proof #1: Batched elliptic curve linear combination check failed
  PASS  batch_verify rejected corrupted C_H in proof #3: Proof #3: QAP divisibility check failed

[7] Soundness Verification (Forged Witness, Quotient, Commitment, Evaluation)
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

[8] Zero-Knowledge Randomized Blinding Verification
  PASS  two independent proofs for same witness (x=3) both verify,
        yet all commitments, blinded evaluations, and opening responses differ
        (eval_a_1=0x83b1b70a93cef961f2371a198259ab88e277f8410d57c7b1d543d3f2c31f759... vs eval_a_2=0x9ba32cc3259e3dba92898f83aa147b5696865325b75b6aa5d9dc46d20896976...)

ALL 8 VERIFICATION SUITES PASSED in 4.04s
```
