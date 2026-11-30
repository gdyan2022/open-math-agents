import BinaryPrefixComponentBound
import Mathlib.Data.Nat.Size

/-! A finite upper bound for the next abundance component can be iterated.
The binary component remains in the residual set throughout the comparison. -/
namespace FermatComponentLookahead
open Finset
open FermatAdaptiveSeparation (ratio unit join)

def check (A L R D : ℕ) (score : ℚ) : List ℕ→Bool
  | [] => decide ((2*R*D).size*2^(R-1)<A)
  | u::us => decide (u.size≤A ∧ score<2*(1-(R:ℚ)/((u:ℚ)+1))) &&
    check A L (R-1) (D*u) (score*unit L) us

private theorem next {U : Finset ℕ} {w : ℕ→ℕ} {N d R u : ℕ} {score : ℚ}
    (cnt : U.card≤R) (rate : ratio N d≤ score) (perfect : ratio N d*(∏p∈U,unit (w p))=2)
    (gap : score<2*(1-(R:ℚ)/((u:ℚ)+1))) : ∃p∈U,w p≤u := by
  by_contra! miss
  have mass:=FermatEleventhAbundance.tail_product (fun p=>1/(w p:ℚ)) U
    (fun p=>one_div_nonneg.mpr (Nat.cast_nonneg _))
  have nn : 0≤ratio N d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have z:=mul_le_mul_of_nonneg_left mass nn
  change ratio N d*((∏p∈U,unit (w p))*(1-∑p∈U,1/(w p:ℚ)))≤ratio N d*1 at z
  rw [←mul_assoc,perfect,mul_one] at z
  have upper : (∑p∈U,1/(w p:ℚ)) ≤ (R:ℚ)/((u:ℚ)+1) := by
    calc _ ≤ ∑_p∈U,1/((u:ℚ)+1) := sum_le_sum (fun p hp=>one_div_le_one_div_of_le
            (by positivity) (by exact_mod_cast miss p hp))
         _ = (U.card:ℚ)/((u:ℚ)+1) := by rw [sum_const,nsmul_eq_mul]; ring
         _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast cnt) (by positivity)
  linarith only [z,upper,rate,gap]

theorem impossible {U : Finset ℕ} {w : ℕ→ℕ} {N d D R A a L : ℕ} {score : ℚ} {p : ℕ}
    (steps : List ℕ) (good : check A L R D score steps=true) (lp : 0<L)
    (minW : ∀q∈U,L≤w q) (p0 : p∈U) (huge : w p=2^a) (lower : A≤a)
    (den : 0<d) (cap : d≤D) (cnt : U.card≤R) (rate : ratio N d≤ score)
    (perfect : ratio N d*(∏q∈U,unit (w q))=2) : False := by
  induction steps generalizing U N d D R score with
  | nil =>
    have cm:=UnitaryResidualComponents.component_bound den cap cnt (fun q hq=>lp.trans_le (minW q hq)) perfect p p0
    have h:=cm.trans (Nat.pow_le_pow_left (Nat.lt_size_self (2*R*D)).le (2^(R-1)))
    rw [huge,←pow_mul] at h
    have le:=(Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
    have lt:=of_decide_eq_true (show decide ((2*R*D).size*2^(R-1)<A)=true from good)
    omega
  | cons u us ih =>
    obtain ⟨test,rec⟩:=Bool.and_eq_true_iff.mp good
    obtain ⟨ub,gap⟩:=of_decide_eq_true test
    obtain ⟨q,qm,qu⟩:=next cnt rate perfect gap
    have qp : 0<w q := lp.trans_le (minW q qm)
    have sep : p≠q := by
      intro e
      have le : 2^a≤u := by simpa only [←e,huge] using qu
      exact (not_lt_of_ge le) ((Nat.lt_size_self u).trans_le (Nat.pow_le_pow_right (by decide) (ub.trans lower)))
    have lhs:=mem_erase.mpr ⟨sep,p0⟩
    have count : (U.erase q).card ≤ R-1 := by rw [card_erase_of_mem qm]; omega
    have den2:=Nat.mul_pos den qp
    have sm : unit (w q)≤unit L := add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le
      (by exact_mod_cast lp) (by exact_mod_cast minW q qm))
    have nn : 0≤ratio N d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have nn2 : 0≤unit (w q) := add_nonneg zero_le_one (div_nonneg zero_le_one (Nat.cast_nonneg _))
    have rate2 : ratio (N*(w q+1)) (d*w q)≤ score*unit L := by
      rw [←join den qp]
      exact mul_le_mul rate sm nn2 (nn.trans rate)
    have total : ratio (N*(w q+1)) (d*w q)*(∏t∈U.erase q,unit (w t))=2 := by
      rw [←join den qp,mul_assoc,mul_prod_erase U (fun t=>unit (w t)) qm]
      exact perfect
    exact ih rec (fun t ht=>minW t (mem_of_mem_erase ht)) lhs den2 (Nat.mul_le_mul cap qu) count rate2 total

end FermatComponentLookahead
#print axioms FermatComponentLookahead.impossible
