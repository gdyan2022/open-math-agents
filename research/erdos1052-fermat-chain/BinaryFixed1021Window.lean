import BinaryFixed1021Support
import FermatFixed1021Second
import BinaryFixedPartnerPhase

namespace FermatFixed1021Box
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool1021

open FermatK4MultiplierWindow FermatBinaryPartition FermatGlobalPartnerPeriod
def grid : Finset ℕ := {1,65537,784129,4295098369,51389462273,614858288641}
def cut (d : ℕ) : ℕ := if d=1 then 47 else if d=65537 then 31 else if d=784129 then 27 else if d=4295098369 then 15 else if d=51389462273 then 11 else if d=614858288641 then 8 else 0
def pureCost : ℚ := FermatFixedPoolSmooth.price 65537 784129 grid cut
def repeatFactor : ℚ := factor 784129 48 4 4
theorem nonnegative : 0≤repeatFactor := by decide +kernel
abbrev goalBox (X : Finset ℕ) := Bounds X FermatFixed1021Second.common FermatFixed1021Second.maximum
structure Context (X : Finset ℕ) : Prop where
  law : Laws X w.pool.toFinset
  sub : X⊆w.pool.toFinset
  high : ratio X≤target
  low : target*(1-budget 100000000000000 (available X).card pureCost) ≤ repeatFactor*ratio X
theorem legal {n m : ℕ} (h : Branch n 784129 m) : selected n w.pool.toFinset ⊆ outside n 784129 := by
  have proper : ∀p∈w.pool,p≠2 ∧ p≠65537 ∧ p≠784129 ∧ p∉FermatBand7933.core := by decide +kernel
  intro p hp
  obtain ⟨ml,mp⟩:=mem_filter.mp hp
  obtain ⟨t,z,y,c⟩:=proper p (List.mem_toFinset.mp ml)
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨t,mp⟩,by simp [z,y]⟩,c⟩
theorem powers {n m : ℕ} (h : Branch n 784129 m) (bad : ¬Squarefree (seed n)) :
    48≤n.factorization 2 ∧ 4≤n.factorization 65537 ∧ 4≤n.factorization 784129 := by
  have a:=FermatPeriodFrontier.exponent_lower h bad
  have ord : ({65537,784129}:Finset ℕ)={784129,65537} := pair_comm _ _
  have zd:=FermatLowDirectPhase.divisible h.perfect (ord ▸ h.repeats) h.lower h.upper (ord ▸ base h)
  have pos (p : ℕ) (mem : p∈({65537,784129}:Finset ℕ)) : 2≤n.factorization p :=
    (((h.repeats p).mp mem).1.pow_dvd_iff_le_factorization h.perfect.2.ne').mp ((h.repeats p).mp mem).2.2
  have zp:=pos 65537 (by decide)
  have yp:=pos 784129 (by decide)
  have yf:=FermatFixedPartnerPhase.phase1021 h
  exact ⟨by omega,by omega,by omega⟩
theorem context {n m : ℕ} (h : Branch n 784129 m) (bad : ¬Squarefree (seed n)) : Context (selected n w.pool.toFinset) := by
  have lg:=legal h
  obtain ⟨a,e,f⟩:=powers h bad
  have g : grid⊆rectangle 65537 784129 3 3 := by decide +kernel
  have ok:=rect_ok (by norm_num1 : Nat.Prime 65537) ((h.repeats 784129).mp (by simp)).1 3 3
  obtain ⟨hi,lo⟩:=FermatFixedPoolActual.bounds (B:=100000000000000) h (by decide) a e f w.pool.toFinset lg
    (fun p mem cap=>List.mem_toFinset.mpr (pool h p mem cap)) grid cut (fun d mem=>ok d (g mem)) (by decide +kernel)
  obtain ⟨need,clash⟩:=selected_constraints h w.pool.toFinset lg
  exact ⟨⟨need,clash⟩,filter_subset _ _,hi,lo⟩
end FermatFixed1021Box
