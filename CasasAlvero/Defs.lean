/-
Copyright 2025 The Formal Conjectures Authors. Licensed under Apache-2.0.
Definitions and statements from google-deepmind/formal-conjectures,
FormalConjectures/Paper/CasasAlvero.lean.
-/
module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.RingTheory.Coprime.Basic

@[expose] public section

namespace CasasAlvero

open Polynomial

variable {K L : Type*} [Field K] [Field L] {f : K →+* L}

/--
A polynomial `P` satisfies the Casas-Alvero property if it shares a factor with each
of its Hasse derivatives up to order `d-1`, where `d` is the degree of `P`.
-/
def HasCasasAlveroProp (P : K[X]) : Prop :=
  ∀ i ∈ Finset.range P.natDegree, ¬ IsCoprime P (P.hasseDeriv i)

/-- A stronger version of the Casas-Alvero property, which requires that the polynomial `P`
shares a root with each of its Hasse derivatives up to order `deg P - 1`.
The subscript `r` indicates "root" in the definition. -/

def HasCasasAlveroPropᵣ (P : K[X]) : Prop :=
  ∀ i ∈ Finset.range P.natDegree, ∃ α : K, IsRoot P α ∧ IsRoot (P.hasseDeriv i) α

end CasasAlvero
