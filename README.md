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

- **Characteristic-zero reduction (`CasasAlvero/Reduction.lean`, `CasasAlvero/RootProducts.lean`, `CasasAlvero/Degrees.lean`):** Embeds $K$ in its algebraic closure, picks a valuation subring $A$ dominating $(p) \subset \mathbb{Z}$ (so its residue field has characteristic $p$), translates by the witness root $r_c$ for the exceptional index $e$ ($e = 0$ for $n = p^k$ and $e = p^k$ for $n = 2p^k$), and scales by the maximum valuation distance $z = r_m - r_c$ so the reduced roots include both $0$ and $1$. In residue characteristic $p$, translated powers $(X + b)^{p^k}$ have no intermediate coefficients ($0 < i < p^k$), while $(X + b)^{2p^k}$ can have intermediate coefficients only at $i = p^k$ (`sparse_prime_power`, `sparse_double_power`). Together with the fact that the highest non-zero coefficient below degree $n$ is translation-invariant (`residue_rigidity`), the transferred Casas–Alvero conditions force the reduced polynomial $Q$ to equal $X^n$, contradicting $Q(1) = 0$.
- **Characteristic-$p$ counterexample (`CasasAlvero/Counterexample.lean`):** Explicitly verifies `HasCasasAlveroProp` and non-pure-power structure for $X^{p+1} - X^p$ over a field of characteristic $p$.

## Verification

- Lean toolchain: `leanprover/lean4:v4.35.0-rc2` (`Mathlib v4.35.0-rc2`)
- `sorry` count outside `Challenge.lean`: **0** (`0` `native_decide`)
- Axioms: `[propext, Classical.choice, Quot.sound]` only
- Checked by `lake build`, `lake env leanchecker Solution`, and Palomar Comparator (`definition_names: []`) across Lean's default kernel, **NanoDa**, and **con-ron**.

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`Codex in Orca / gpt-6.2-astra`) read the cited 2007 paper and the pinned `FormalConjectures` specification and drafted the Lean 4 proof modules (`CasasAlvero/*.lean`), `Challenge.lean`/`Solution.lean` packaging, and verification scripts.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited byte-for-byte statement and definition fidelity against `FormalConjectures/Paper/CasasAlvero.lean` (`f606af160664c5a10952e9a957b100a1cd45bbeb`), Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent kernel verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.

## Attribution & License

- Licensed under the **Apache License 2.0** (see [`LICENSE`](LICENSE)).
- Definitions and theorem signatures in `Challenge.lean` and `CasasAlvero/Defs.lean` are derived from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/Paper/CasasAlvero.lean`, Copyright 2025 The Formal Conjectures Authors, Apache-2.0).
- All proofs and supporting modules are original Lean 4 code written under the direction of Eonwoo Yoo (`yooeonwoo`) with AI coding assistance (`Codex in Orca / gpt-6.2-astra`), as detailed under *Development & Verification* above.
