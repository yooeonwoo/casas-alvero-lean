module

public import CasasAlvero.Defs
public import CasasAlvero.Reduction
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace CasasAlvero
open Polynomial

variable {K : Type*} [Field K] [CharZero K]

private theorem degree_cases (P : K[X]) (hP : Monic P) (p k e : ℕ) (hp : p.Prime)
    (hd : (P.natDegree = p^k ∧ e = 0) ∨ (P.natDegree = 2*p^k ∧ e = p^k))
    (hCA : HasCasasAlveroProp P) : ∃ α : K, P = (X - C α)^P.natDegree := by
  classical
  let L := AlgebraicClosure K
  let f := algebraMap K L
  let Q := P.map f
  let xs := Q.roots.toList
  let r (i : Fin xs.length) : L := xs[i.val]
  have hlen : Fintype.card (Fin xs.length) = P.natDegree := by
    rw [Fintype.card_fin, show xs.length = Q.roots.card from Multiset.length_toList _,
      ← (IsAlgClosed.splits Q).natDegree_eq_card_roots]
    exact natDegree_map _
  have hprod : Q = rootProduct r 0 := by
    calc
      Q = (Q.roots.map (fun z ↦ X - C z)).prod :=
        (IsAlgClosed.splits Q).eq_prod_roots_of_monic (hP.map f)
      _ = (xs.map (fun z ↦ X - C z)).prod := (Multiset.prod_map_toList ..).symm
      _ = rootProduct r 0 := by
        rw [← List.ofFn_getElem_eq_map, Fin.prod_ofFn]
        simp [rootProduct, r, sub_eq_add_neg]
  have hw (i : ℕ) (hi : i < Fintype.card (Fin xs.length)) :
      ∃ j, (rootProduct r (r j)).coeff i = 0 := by
    have hn := hCA i (Finset.mem_range.mpr (hlen ▸ hi))
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L] at hn
    obtain ⟨z, hz⟩ := Classical.not_forall.mp hn
    have hpair := not_or.mp hz
    have hzQ : Q.eval z = 0 := by
      rw [show Q = P.map (algebraMap K L) from rfl, eval_map_algebraMap]
      exact not_not.mp hpair.1
    have hzD : (taylor z Q).coeff i = 0 := by
      rw [taylor_coeff, show Q = P.map (algebraMap K L) from rfl, hasseDeriv_map,
        eval_map_algebraMap]
      exact not_not.mp hpair.2
    rw [hprod] at hzQ hzD
    have hzprod : (∏ j, (z - r j)) = 0 := by
      simpa only [rootProduct, eval_prod, eval_add, eval_X, eval_C, zero_sub,
        ← sub_eq_add_neg] using hzQ
    obtain ⟨j, _, hj'⟩ := Finset.prod_eq_zero_iff.mp hzprod
    have hj := sub_eq_zero.mp hj'
    exact ⟨j, by simpa only [taylor_rootProduct, add_zero, hj] using hzD⟩
  obtain ⟨c, hc⟩ := roots_constant r p k e hp (hlen.symm ▸ hd) hw
  have hsplit : Q = (X - C (r c)) ^ P.natDegree := by
    rw [hprod, rootProduct]
    simp_rw [hc]
    simp [← hlen, sub_eq_add_neg]
  have hpos : 0 < P.natDegree := by
    have := pow_pos hp.pos k
    rcases hd with h | h <;> omega
  have ha : f (-P.nextCoeff / (P.natDegree : K)) = r c := by
    have hn : f P.nextCoeff = (P.natDegree : L) * (-r c) := by
      rw [← nextCoeff_map f.injective, ← show Q = P.map f from rfl, hsplit,
        (monic_X_sub_C _).nextCoeff_pow, nextCoeff_X_sub_C, nsmul_eq_mul]
    rw [map_div₀, map_neg, map_natCast, hn]
    apply (div_eq_iff (Nat.cast_ne_zero.mpr hpos.ne')).mpr
    ring
  refine ⟨-P.nextCoeff / (P.natDegree : K), Polynomial.map_injective f f.injective ?_⟩
  rw [Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, ha]
  exact hsplit

section conjecture
variable (P : K[X]) (hP : Monic P)
include hP

theorem casas_alvero.prime_power (p k : ℕ) (hp : p.Prime) (hd : P.natDegree = p^k)
    (hP' : HasCasasAlveroProp P) : ∃ α : K, P = (X - C α) ^ P.natDegree := by
  exact degree_cases P hP p k 0 hp (.inl ⟨hd, rfl⟩) hP'

theorem casas_alvero.double_prime_power (p k : ℕ) (hp : p.Prime) (hd : P.natDegree = 2 * p^k)
    (hP' : HasCasasAlveroProp P) : ∃ α : K, P = (X - C α) ^ P.natDegree := by
  exact degree_cases P hP p k (p^k) hp (.inr ⟨hd, rfl⟩) hP'

end conjecture
end CasasAlvero
