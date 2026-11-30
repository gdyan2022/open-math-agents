import BinaryOrdinaryPoolCheck
import FermatFixedPoolChoices
import FermatFixedPoolBounds

/-! Use a complete fixed pool to bound the product of its members
that divide n, retaining all closure and collision conditions. -/
namespace FermatPoolUniform
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatGlobalPartnerPeriod
open FermatFixedPoolActual (selected available target factor)
open FermatFixedPoolForest (budget ratio)
open FermatOrdinaryPool (Window)

set_option maxRecDepth 6000 in
theorem estimates {w : Window} {n m floor : ℕ} (h : Branch n w.y m) (bad : ¬Squarefree (seed n))
    (ne : w.y≠65537) (proper : ∀p∈w.pool, p≠2 ∧ p≠65537 ∧ p≠w.y ∧ p∉FermatBand7933.core)
    (complete : ∀p∈outside n w.y,p≤w.B → p∈w.pool) (grid : Finset ℕ) (cut : ℕ→ℕ)
    (ok : ∀d∈grid,d≠0 ∧ ∀r:ℕ,r.Prime → r∣d → r∈({65537,w.y}:Finset ℕ))
    (before : ∀d∈grid,cut d=0 ∨ 2^(cut d-1)*d≤w.B+1)
    (comparison : (floor:ℚ)/10000000000000*factor w.y 48 4 2 ≤ target*
      (1-budget w.B (3+w.pool.length) (FermatFixedPoolSmooth.price 65537 w.y grid cut))) :
    let X := selected n w.pool.toFinset
    X⊆w.pool.toFinset ∧ ratio X ≤ target ∧ (floor:ℚ)/10000000000000 ≤ ratio X ∧
      (∀p∈X,∀r∈w.pool.toFinset,r.Prime → r≠2 → r∣p+1 → r∈X) ∧
      (∀p∈X,∀q∈X,∀r∈({223,7933,19423}:Finset ℕ)∪X,r∣p+1 → r∣q+1 → p=q) := by
  let X := selected n w.pool.toFinset
  have legal : X⊆outside n w.y := by
    intro p hp
    obtain ⟨ml,mp⟩:=mem_filter.mp hp
    obtain ⟨t,z,y,c⟩:=proper p (List.mem_toFinset.mp ml)
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨t,mp⟩,by simp [z,y]⟩,c⟩
  have ord : ({65537,w.y}:Finset ℕ)={w.y,65537} := pair_comm _ _
  have zd := FermatLowDirectPhase.divisible h.perfect (ord ▸ h.repeats) h.lower h.upper (ord ▸ base h)
  have rp (p : ℕ) (mp : p∈({65537,w.y}:Finset ℕ)) : 2 ≤ n.factorization p :=
    (((h.repeats p).mp mp).1.pow_dvd_iff_le_factorization h.perfect.2.ne').mp ((h.repeats p).mp mp).2.2
  have zpos:=rp 65537 (by simp)
  have a:=FermatPeriodFrontier.exponent_lower h bad
  obtain ⟨hi,lo⟩:=FermatFixedPoolActual.bounds (B:=w.B) h ne (by omega : 48 ≤ n.factorization 2)
    (by omega : 4 ≤ n.factorization 65537) (rp w.y (by simp)) w.pool.toFinset legal
    (fun p mem cap=>List.mem_toFinset.mpr (complete p mem cap)) grid cut ok before
  have card : (available X).card ≤ 3+w.pool.length :=
    (FermatFixedPoolActual.available_le n w.pool.toFinset).trans (Nat.add_le_add_left w.pool.toFinset_card_le 3)
  have cast : ((available X).card:ℚ) ≤ (3+w.pool.length:ℕ) := by exact_mod_cast card
  have monot : budget w.B (available X).card (FermatFixedPoolSmooth.price 65537 w.y grid cut) ≤
      budget w.B (3+w.pool.length) (FermatFixedPoolSmooth.price 65537 w.y grid cut) := by
    unfold budget
    have num : (2:ℚ)*(available X).card ≤ 2*(3+w.pool.length:ℕ) := mul_le_mul_of_nonneg_left cast (by norm_num)
    exact add_le_add (div_le_div_of_nonneg_right num (add_nonneg (Nat.cast_nonneg w.B) (by norm_num : (0:ℚ)≤1))) (le_refl _)
  have lower := comparison.trans ((mul_le_mul_of_nonneg_left (sub_le_sub_left monot 1)
    (by norm_num [target] : 0 ≤ target)).trans lo)
  have val (x k : ℕ) : (0:ℚ)<1+1/(x:ℚ)^k := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg x) k))
  have pos : 0 < factor w.y 48 4 2 := mul_pos (mul_pos (val _ _) (val _ _)) (val _ _)
  rw [mul_comm (factor w.y 48 4 2)] at lower
  exact ⟨Finset.filter_subset _ _,hi,(mul_le_mul_iff_left₀ pos).mp lower,
    FermatFixedPoolActual.selected_constraints h w.pool.toFinset legal⟩

end FermatPoolUniform
#print axioms FermatPoolUniform.estimates
