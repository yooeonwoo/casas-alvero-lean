# Casas–Alvero Conjecture for Prime Powers and Twice Prime Powers (Lean 4)

Machine-checked Lean 4 formalization of the Graf von Bothmer–Labs–Schicho–van de Woestijne (2007) theorem establishing the **Casas–Alvero conjecture** for monic polynomials of degree $p^k$ and $2p^k$ over any field of characteristic zero, together with the positive-characteristic counterexample $X^{p+1} - X^p$.

All definitions (`HasCasasAlveroProp`, `HasCasasAlveroPropᵣ`) and theorem signatures are reproduced byte-for-byte from `google-deepmind/formal-conjectures` (`FormalConjectures/Paper/CasasAlvero.lean`, Apache-2.0), with all proof bodies written independently from scratch against Mathlib.

## Proved Theorems (`comparator.json`)

| Declaration | Statement | File |
|---|---|---|
| `CasasAlvero.casas_alvero.prime_power` | Over a characteristic-zero field, every monic polynomial of degree $p^k$ ($p$ prime) satisfying `HasCasasAlveroProp` has the form $(X - \alpha)^{p^k}$. | `CasasAlvero/Degrees.lean` |
| `CasasAlvero.casas_alvero.double_prime_power` | Over a characteristic-zero field, every monic polynomial of degree $2p^k$ ($p$ prime) satisfying `HasCasasAlveroProp` has the form $(X - \alpha)^{2p^k}$. | `CasasAlvero/Degrees.lean` |
| `CasasAlvero.casas_alvero.positive_char_counterexample` | For every prime $p$, $X^{p+1} - X^p$ over a field of characteristic $p$ is monic, satisfies `HasCasasAlveroProp`, and is not a power of a linear polynomial. | `CasasAlvero/Counterexample.lean` |

## Proof Outline

- **Characteristic-zero reduction (`CasasAlvero/Reduction.lean`, `CasasAlvero/RootProducts.lean`, `CasasAlvero/Degrees.lean`):** Reduces `HasCasasAlveroProp` to normalized roots via valuation-ring specialization over a prime $p$, recovering the $p^k$ and $2p^k$ cases directly without requiring weighted projective scheme machinery.
- **Characteristic-$p$ counterexample (`CasasAlvero/Counterexample.lean`):** Explicitly verifies `HasCasasAlveroProp` and non-pure-power structure for $X^{p+1} - X^p$ over `ZMod p`.

## Verification

- Lean toolchain: `leanprover/lean4:v4.35.0-rc2` (`Mathlib v4.35.0-rc2`)
- `sorry` count outside `Challenge.lean`: **0** (`0` `native_decide`)
- Axioms: `[propext, Classical.choice, Quot.sound]` only
- Checked by `lake build`, `lake env leanchecker Solution`, and Palomar Comparator (`definition_names: []`) across Lean's default kernel, **NanoDa**, and **con-ron**.

## Attribution & License

- Licensed under the **Apache License 2.0** (see [`LICENSE`](LICENSE)).
- Definitions and theorem signatures in `Challenge.lean` and `CasasAlvero/Defs.lean` are derived from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Paper/CasasAlvero.lean`, Copyright 2025 The Formal Conjectures Authors, Apache-2.0).
- All proofs and supporting modules are original work by Eonwoo Yoo (`yooeonwoo`).
