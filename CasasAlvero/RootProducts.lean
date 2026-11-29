module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CasasAlvero
open Polynomial

variable {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S]

/-- The monic split polynomial in the coordinate with origin at `b`. -/
noncomputable def rootProduct (r : ι → R) (b : R) : R[X] :=
  ∏ j, (X + C (b - r j))

theorem map_rootProduct (f : R →+* S) (r : ι → R) (b : R) :
    (rootProduct r b).map f = rootProduct (fun j ↦ f (r j)) (f b) := by
  simp [rootProduct, Polynomial.map_prod]

theorem taylor_rootProduct (r : ι → R) (a b : R) :
    taylor a (rootProduct r b) = rootProduct r (a+b) := by
  change taylorAlgHom a _ = _
  simp only [rootProduct, map_prod]
  apply Finset.prod_congr rfl
  intro j _
  change taylor a (X + C _) = _
  rw [map_add, taylor_X, taylor_C, add_sub_assoc, C_add]
  abel

theorem rootProduct_monicDegree [Nontrivial R] (r : ι → R) (a : R) :
    IsMonicOfDegree (rootProduct r a) (Fintype.card ι) := by
  constructor
  · unfold rootProduct
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _]
    simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  · exact monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

theorem eval_rootProduct (r : ι → R) (a : R) (j : ι) :
    (rootProduct r a).eval (r j - a) = 0 := by
  classical
  simp only [rootProduct, eval_prod, eval_add, eval_X, eval_C]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  abel

theorem rootProduct_scale {K : Type*} [Field K] (r : ι → K) (a b u : K) :
    rootProduct (fun j ↦ (r j - a) * u) ((b - a) * u) =
      (rootProduct r b).scaleRoots u := by
  classical
  unfold rootProduct
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj, mul_scaleRoots_of_noZeroDivisors, X_add_C_scaleRoots, ih]
    congr 3
    ring

/-- In a centered counterexample, the highest coefficient of the difference from
the leading monomial survives every translation. -/
theorem residue_rigidity {F : Type*} [Field F] {n e : ℕ} (hn : 0 < n)
    (Q : F[X]) (hm : IsMonicOfDegree Q n) (he : Q.coeff e = 0)
    (h0 : Q.coeff 0 = 0) (he' : e < n)
    (hw : ∀ i < n, ∃ b : F, (taylor b Q).coeff i = 0)
    (hs : ∀ (b : F) i, i < n → i ≠ 0 → i ≠ e → ((X + C b)^n).coeff i = 0) :
    Q = X^n := by
  by_contra hne
  let D := Q - X^n
  have hD : D ≠ 0 := sub_ne_zero.mpr hne
  have hi : D.natDegree < n := hm.natDegree_sub_X_pow hn.ne'
  have hl : D.coeff D.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hD
  have hcoeff (j : ℕ) (hj : j < n) : D.coeff j = Q.coeff j := by
    simp [D, coeff_X_pow, hj.ne]
  have hi0 : D.natDegree ≠ 0 := fun eq ↦ hl (eq ▸ (hcoeff 0 hn).trans h0)
  have hie : D.natDegree ≠ e := fun eq ↦ hl (eq ▸ (hcoeff e he').trans he)
  obtain ⟨b, hb⟩ := hw _ hi
  have hh := coeff_taylor_natDegree b D
  change _ = D.coeff D.natDegree at hh
  apply hl
  rw [← hh]
  change (taylor b (Q - X^n)).coeff D.natDegree = 0
  rw [map_sub, coeff_sub, hb, taylor_X_pow, hs b _ hi hi0 hie, sub_zero]

theorem sparse_prime_power {F : Type*} [Field F] (p k : ℕ) [Fact p.Prime] [CharP F p]
    (b : F) (i : ℕ) (hi : i < p^k) (hi0 : i ≠ 0) :
    ((X + C b)^(p^k)).coeff i = 0 := by
  rw [add_pow_char_pow _ _ p k, ← C_pow, coeff_add, coeff_X_pow, coeff_C]
  simp [hi.ne, hi0]

theorem sparse_double_power {F : Type*} [Field F] (p k : ℕ) [Fact p.Prime] [CharP F p]
    (b : F) (i : ℕ) (hi : i < 2*p^k) (hi0 : i ≠ 0) (hie : i ≠ p^k) :
    ((X + C b)^(2*p^k)).coeff i = 0 := by
  let q := p^k
  have hpoly : (X + C b)^(2*q) =
      X^(2*q) + C (b^q+b^q)*X^q + C ((b^q)^2) := by
    rw [mul_comm 2 q, pow_mul, pow_mul, show (X + C b)^q = X^q + C (b^q) by
      rw [C_pow, add_pow_char_pow _ _ p k]]
    simp only [C_add, C_pow]
    ring
  rw [hpoly]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, q]
  simp [hi.ne, hi0, hie]

end CasasAlvero
