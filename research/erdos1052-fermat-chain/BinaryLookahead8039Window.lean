import BinaryFixed8039Window
import BinaryPoolLookahead

/-! Abundance data and lookahead component estimates at the cutoff $10^{14}$. -/
namespace FermatFixed8039Look
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatK4MultiplierWindow FermatBinaryPartition FermatGlobalPartnerPeriod
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatFixed8039Box (legal powers grid cut pureCost repeatFactor)
structure Context (J : ℕ) (X : Finset ℕ) : Prop where
  law : Laws X w.pool.toFinset
  sub : X⊆w.pool.toFinset
  high : ratio X≤target
  low : target*(1-budget 100000000000000 (available X).card pureCost) ≤ repeatFactor*ratio X
  close : ∀Y P : Finset ℕ,Bounds X Y P → ∀L R N d : ℕ, ∀steps : List ℕ,0<L → L≤100000000000001 →
    (∀p∈P\Y,L≤p) → J+3≤R+(core∪Y).card → 0<d →
    (∏p∈core∪Y,FermatAdaptiveSeparation.unit p)=FermatAdaptiveSeparation.ratio N d →
    FermatComponentLookahead.check 198529729136 L R d (FermatAdaptiveSeparation.ratio N d) steps=true → False

theorem context {n m J : ℕ} (h : Branch n 1543489 m) (bad : ¬Squarefree (seed n)) (few : (ordinary n {65537,1543489}).card≤J) : Context J (selected n w.pool.toFinset) := by
  have lg:=legal h
  obtain ⟨a,e,f⟩:=powers h bad
  have g : grid⊆rectangle 65537 1543489 3 3 := by decide +kernel
  have ok:=rect_ok (by norm_num1 : Nat.Prime 65537) ((h.repeats 1543489).mp (by simp)).1 3 3
  obtain ⟨hi,lo⟩:=FermatFixedPoolActual.bounds (B:=100000000000000) h (by decide) a e f w.pool.toFinset lg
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
end FermatFixed8039Look
