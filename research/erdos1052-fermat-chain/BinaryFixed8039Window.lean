import BinaryFixed8039Support
import FermatFixed8039Higher
import BinaryPrefixComponentBound

namespace FermatFixed8039Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large

open FermatK4MultiplierWindow FermatBinaryPartition FermatGlobalPartnerPeriod
def grid : Finset ℕ := {1,65537,1543489,4295098369,101155638593,2382358293121}
def cut (d : ℕ) : ℕ := if d=1 then 47 else if d=65537 then 31 else if d=1543489 then 26 else if d=4295098369 then 15 else if d=101155638593 then 10 else if d=2382358293121 then 6 else 0
def pureCost : ℚ := FermatFixedPoolSmooth.price 65537 1543489 grid cut
def repeatFactor : ℚ := factor 1543489 128 16 8
theorem nonnegative : 0≤repeatFactor := by decide +kernel
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
abbrev goalBox (_X : Finset ℕ) := False
structure Context (X : Finset ℕ) : Prop where
  law : Laws X w.pool.toFinset
  sub : X⊆w.pool.toFinset
  high : ratio X≤target
  low : target*(1-budget 100000000000000 (available X).card pureCost) ≤ repeatFactor*ratio X
  fail : ∀S:Finset ℕ,S⊆X → ∀N d R b:ℕ, 7≤R → 2≤b → 53≤R+(core∪S).card → 0<d →
    (∏p∈core∪S,FermatAdaptiveSeparation.unit p)=FermatAdaptiveSeparation.ratio N d →
    2*R*d≤2^b → b*2^(R-1)<198529729136 → False
theorem legal {n m : ℕ} (h : Branch n 1543489 m) : selected n w.pool.toFinset ⊆ outside n 1543489 := by
  have proper : ∀p∈w.pool,p≠2 ∧ p≠65537 ∧ p≠1543489 ∧ p∉FermatBand7933.core := by decide +kernel
  intro p hp
  obtain ⟨ml,mp⟩:=mem_filter.mp hp
  obtain ⟨t,z,y,c⟩:=proper p (List.mem_toFinset.mp ml)
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨t,mp⟩,by simp [z,y]⟩,c⟩
theorem powers {n m : ℕ} (h : Branch n 1543489 m) (bad : ¬Squarefree (seed n)) :
    128≤n.factorization 2 ∧ 16≤n.factorization 65537 ∧ 8≤n.factorization 1543489 := by
  have a:=FermatPeriodFrontier.exponent_lower h bad
  have ord : ({65537,1543489}:Finset ℕ)={1543489,65537} := pair_comm _ _
  have zd:=FermatLowDirectPhase.divisible h.perfect (ord ▸ h.repeats) h.lower h.upper (ord ▸ base h)
  have pos (p : ℕ) (mem : p∈({65537,1543489}:Finset ℕ)) : 2≤n.factorization p :=
    (((h.repeats p).mp mem).1.pow_dvd_iff_le_factorization h.perfect.2.ne').mp ((h.repeats p).mp mem).2.2
  have zp:=pos 65537 (by decide)
  have yp:=pos 1543489 (by decide)
  have yf:=FermatFixed8039Higher.partner_phase h
  change 65536∣n.factorization 1543489 at yf
  have bound:=FermatLastBinaryPeriod.squarefree_below h
  have ab : 198529729136 ≤ n.factorization 2 := by by_contra! sm; exact bad (bound sm)
  exact ⟨by omega,by omega,by omega⟩
theorem context {n m : ℕ} (h : Branch n 1543489 m) (bad : ¬Squarefree (seed n)) (few : (ordinary n {65537,1543489}).card≤50) : Context (selected n w.pool.toFinset) := by
  have lg:=legal h
  obtain ⟨a,e,f⟩:=powers h bad
  have g : grid⊆rectangle 65537 1543489 3 3 := by decide +kernel
  have ok:=rect_ok (by norm_num1 : Nat.Prime 65537) ((h.repeats 1543489).mp (by simp)).1 3 3
  obtain ⟨hi,lo⟩:=FermatFixedPoolActual.bounds (B:=100000000000000) h (by decide) a e f w.pool.toFinset lg
    (fun p mem cap=>List.mem_toFinset.mpr (pool h p mem cap)) grid cut (fun d mem=>ok d (g mem)) (by decide +kernel)
  obtain ⟨need,clash⟩:=selected_constraints h w.pool.toFinset lg
  refine ⟨⟨need,clash⟩,filter_subset _ _,hi,lo,?_⟩
  intro S ss N d R b _ _ count dp num cap lt
  have su : core∪S⊆ordinary n {65537,1543489} := union_subset (base h) (fun _ s=> (mem_sdiff.mp (lg (ss s))).1)
  have bound:=FermatPrefixComponent.estimate h (core∪S) su few count dp num cap
  exact bad (FermatLastBinaryPeriod.squarefree_below h (bound.trans_lt lt))
end FermatFixed8039Box
