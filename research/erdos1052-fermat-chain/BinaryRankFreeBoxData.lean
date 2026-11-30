import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixed8039Sets5
import BinaryFixed8039Window

/-! Abundance and unique-supplier constraints covering every possible small-window selection. -/
namespace FermatRankFreeBoxes
open Finset FermatFixedBox FermatFixedPoolForest FermatFixedPoolActual FermatFixedPool8039Large
open FermatFixed8039Box
open FermatK4MultiplierWindow FermatBinaryPartition FermatGlobalPartnerPeriod
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
structure Abundance (X : Finset ℕ) : Prop where
  law : Laws X w.pool.toFinset
  sub : X⊆w.pool.toFinset
  high : ratio X≤target
  low : target*(1-budget 100000000000000 (available X).card pureCost) ≤ repeatFactor*ratio X
theorem abundance {n m : ℕ} (h : Branch n 1543489 m) (bad : ¬Squarefree (seed n)) : Abundance (selected n w.pool.toFinset) := by
  have lg:=legal h
  obtain ⟨a,e,f⟩:=powers h bad
  have g : grid⊆rectangle 65537 1543489 3 3 := by decide +kernel
  have ok:=rect_ok (by norm_num1 : Nat.Prime 65537) ((h.repeats 1543489).mp (by simp)).1 3 3
  obtain ⟨hi,lo⟩:=FermatFixedPoolActual.bounds (B:=100000000000000) h (by decide) a e f w.pool.toFinset lg
    (fun p mem cap=>List.mem_toFinset.mpr (pool h p mem cap)) grid cut (fun d mem=>ok d (g mem)) (by decide +kernel)
  obtain ⟨need,clash⟩:=selected_constraints h w.pool.toFinset lg
  exact ⟨⟨need,clash⟩,filter_subset _ _,hi,lo⟩

def boxes : Fin 25 → Finset ℕ × Finset ℕ := ![(set140,set268),(set150,set322),(set155,set317),(set169,set175),(set132,set192),(set146,set201),(set147,set240),(set153,set230),(set134,set291),(set138,set346),(set119,set223),(set116,set301),(set120,set295),(set122,set300),(set101,set221),(set105,set297),(set102,set233),(set104,set260),(set58,set398),(set66,set393),(set73,set396),(set51,set385),(set59,set392),(set53,set382),(set67,set377)]
def covered (X:Finset ℕ):Prop:=∃i:Fin 25,Bounds X (boxes i).1 (boxes i).2
end FermatRankFreeBoxes
