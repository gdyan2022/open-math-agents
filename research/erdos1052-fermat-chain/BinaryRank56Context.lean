import BinaryRank56Window
import BinaryLookahead8039Window

/-! Finite-window proof at the remaining period 8039. -/
namespace FermatRank56Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatK4MultiplierWindow FermatBinaryPartition FermatGlobalPartnerPeriod
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
def grid : Finset ℕ := {1,65537,1543489,4295098369,101155638593,2382358293121,281487861809153}
def cut (d:ℕ) : ℕ := if d=1 then 52 else if d=65537 then 36 else if d=1543489 then 31 else if d=4295098369 then 20 else if d=101155638593 then 15 else if d=2382358293121 then 11 else if d=281487861809153 then 4 else 0
def pureCost : ℚ := FermatFixedPoolSmooth.price 65537 1543489 grid cut
def repeatFactor : ℚ := factor 1543489 128 16 8
theorem nonnegative : 0≤repeatFactor := by decide +kernel
theorem legal {n m : ℕ} (h : Branch n 1543489 m) : selected n w.pool.toFinset ⊆ outside n 1543489 := by
  have proper : ∀p∈w.pool,p≠2 ∧ p≠65537 ∧ p≠1543489 ∧ p∉FermatBand7933.core := by decide +kernel
  intro p hp
  obtain ⟨ml,mp⟩:=mem_filter.mp hp
  obtain ⟨t,z,y,c⟩:=proper p (List.mem_toFinset.mp ml)
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨t,mp⟩,by simp [z,y]⟩,c⟩
structure Context (J : ℕ) (X : Finset ℕ) : Prop where
  law : Laws X w.pool.toFinset
  sub : X⊆w.pool.toFinset
  high : ratio X≤target
  low : target*(1-budget 3000000000000000 (available X).card pureCost) ≤ repeatFactor*ratio X
  close : ∀Y P : Finset ℕ,Bounds X Y P → ∀L R N d : ℕ, ∀steps : List ℕ,0<L → L≤3000000000000001 →
    (∀p∈P\Y,L≤p) → J+3≤R+(core∪Y).card → 0<d →
    (∏p∈core∪Y,FermatAdaptiveSeparation.unit p)=FermatAdaptiveSeparation.ratio N d →
    FermatComponentLookahead.check 198529729136 L R d (FermatAdaptiveSeparation.ratio N d) steps=true → False

theorem context {n m J : ℕ} (pool : ∀{n m:ℕ}, Branch n 1543489 m → ∀p∈outside n 1543489,p≤w.B → p∈w.pool) (h : Branch n 1543489 m) (bad : ¬Squarefree (seed n)) (few : (ordinary n {65537,1543489}).card≤J) : Context J (selected n w.pool.toFinset) := by
  have lg:=legal h
  obtain ⟨a,e,f⟩:=FermatFixed8039Box.powers h bad
  have g : grid⊆rectangle 65537 1543489 4 4 := by decide +kernel
  have ok:=rect_ok (by norm_num1 : Nat.Prime 65537) ((h.repeats 1543489).mp (by simp)).1 4 4
  obtain ⟨hi,lo⟩:=FermatFixedPoolActual.bounds (B:=3000000000000000) h (by decide) a e f w.pool.toFinset lg
    (fun p mem cap=>List.mem_toFinset.mpr (pool h p mem cap)) grid cut (fun d mem=>ok d (g mem)) (by decide +kernel)
  obtain ⟨need,clash⟩:=selected_constraints h w.pool.toFinset lg
  refine ⟨⟨need,clash⟩,filter_subset _ _,hi,lo,?_⟩
  intro Y P bound L R N d steps lp rangeL cs count dp num check
  have heavy : ∀p∈({2,65537,1543489}:Finset ℕ),w.B+1≤FermatResidualActual.weight n p := by
    intro p mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl
    · exact (by decide +kernel : w.B+1≤2^128).trans (Nat.pow_le_pow_right (by decide) a)
    · exact (by decide +kernel : w.B+1≤65537^16).trans (Nat.pow_le_pow_right (by decide) e)
    · exact (by decide +kernel : w.B+1≤1543489^8).trans (Nat.pow_le_pow_right (by decide) f)
  have low : 198529729136≤n.factorization 2 := by by_contra! small; exact bad (FermatLastBinaryPeriod.squarefree_below h small)
  exact FermatPoolLookahead.rule (w:=w) h lg (pool h) heavy few low Y P bound lp rangeL cs count dp num steps check
end FermatRank56Midwindow
