import FermatFixed1021Second
import FermatFixedPoolChoices

/-! The 17-element cover of the second window leaves too little abundance
even if every candidate is included. Counts of available targets may be
bounded uniformly by 3+17 at this stage. -/
namespace FermatFixed1021Elimination
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatFixedPoolActual
open FermatFixed1021Second
open FermatFixedPoolForest (ratio budget)
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933

private def grid:Finset ℕ:=rectangle 65537 partner 4 3
private def cut (d:ℕ):ℕ:=if d ≤ hi+1 then ((hi+1)/d).log2+1 else 0
private def smooth:ℚ:=FermatFixedPoolSmooth.price 65537 partner grid cut

theorem comparison : factor partner 48 4 4*ratio large <
    target*(1-budget hi (3+large.card) smooth) := by decide +kernel

private theorem monotone {A S:Finset ℕ} (sub:A⊆S) : ratio A ≤ ratio S :=
  prod_le_prod_of_subset_of_one_le sub
    (fun p _=>add_nonneg zero_le_one (div_nonneg zero_le_one (Nat.cast_nonneg p)))
    (fun p _ _=>le_add_of_nonneg_right (div_nonneg zero_le_one (Nat.cast_nonneg p)))

private theorem charge {B c s:ℕ} (e:ℚ) (le:c ≤ s) : budget B c e ≤ budget B s e := by
  unfold budget
  exact add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by norm_num))
    (add_nonneg (Nat.cast_nonneg B) zero_le_one)) (le_refl e)

theorem excluded {n m:ℕ} (h:Branch n partner m) (L:Finset ℕ)
    (legal:selected n L⊆outside n partner)
    (first:∀p∈outside n partner,p ≤ lo → p∈L)
    (small:common⊆selected n L) (big:selected n L⊆maximum)
    (al:48 ≤ n.factorization 2) (el:4 ≤ n.factorization 65537)
    (fl:4 ≤ n.factorization partner) : False := by
  have good:∀p∈large,p≠2 ∧ p≠65537 ∧ p≠partner ∧ p∉core:=by decide +kernel
  have useLarge:selected n large⊆outside n partner:=by
    intro p hp
    obtain ⟨pl,pf⟩:=mem_filter.mp hp
    obtain ⟨p2,pz,py,off⟩:=good p pl
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨p2,pf⟩,by simp [pz,py]⟩,off⟩
  have all:=covered h L legal first small big
  have before:∀d∈grid,cut d=0 ∨ 2^(cut d-1)*d ≤ hi+1:=by decide +kernel
  have rk:=bounds h (by decide : partner≠65537) al el fl large useLarge all grid cut
    (rect_ok (by norm_num1) ((h.repeats partner).mp (by simp)).1 4 3) before
  let X:=selected n large
  have low:target*(1-budget hi (available X).card smooth) ≤ factor partner 48 4 4*ratio X:=rk.2
  have sr:ratio X ≤ ratio large:=monotone (filter_subset _ large)
  have bw:=charge (B:=hi) smooth (available_le n large)
  have pos:0 ≤ factor partner 48 4 4:=by decide +kernel
  have smaller:target*(1-budget hi (3+large.card) smooth) ≤ factor partner 48 4 4*ratio large:=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left bw 1) (by norm_num [target])).trans
      (low.trans (mul_le_mul_of_nonneg_left sr pos))
  exact (not_lt_of_ge smaller) comparison

end FermatFixed1021Elimination
#print axioms FermatFixed1021Elimination.comparison
#print axioms FermatFixed1021Elimination.excluded
