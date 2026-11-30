import BinaryFixed8039Sets0
import BinaryFixed8039Sets1
import BinaryFixed8039Sets2
import BinaryFixed8039Sets3
import BinaryFixed8039Sets4
import BinaryFixedPool8039Large
import BinaryRank56Context

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
abbrev oldPool:=FermatFixedPool8039Large.w.pool.toFinset
def boxes : Fin 9 → Finset ℕ × Finset ℕ := ![(FermatFixed8039Box.set140,FermatFixed8039Box.set268),(FermatFixed8039Box.set147,FermatFixed8039Box.set240),(FermatFixed8039Box.set153,FermatFixed8039Box.set230),(FermatFixed8039Box.set116,FermatFixed8039Box.set301),(FermatFixed8039Box.set101,FermatFixed8039Box.set221),(FermatFixed8039Box.set104,FermatFixed8039Box.set260),(FermatFixed8039Box.set58,FermatFixed8039Box.set398),(FermatFixed8039Box.set51,FermatFixed8039Box.set385),(FermatFixed8039Box.set53,FermatFixed8039Box.set382)]
def covered (X : Finset ℕ) := ∃i:Fin 9,Bounds X (boxes i).1 (boxes i).2

theorem box {X Y P:Finset ℕ} (h:Bounds X Y P) (i:Fin 9) (a:(boxes i).1⊆Y∩oldPool)
    (b:P∩oldPool⊆(boxes i).2) : covered (X∩oldPool):=by
  refine ⟨i,⟨?_,?_⟩⟩
  · intro p hp
    obtain ⟨mem,old⟩:=mem_inter.mp (a hp)
    exact mem_inter.mpr ⟨h.lower mem,old⟩
  · intro p hp
    obtain ⟨mem,old⟩:=mem_inter.mp hp
    exact b (mem_inter.mpr ⟨h.upper mem,old⟩)

set_option maxRecDepth 14000 in
theorem restrict_selected (n:ℕ) : selected n FermatRank56Midwindow.w.pool.toFinset∩oldPool=selected n oldPool:=by
  have sub : oldPool⊆FermatRank56Midwindow.w.pool.toFinset := by decide +kernel
  ext p
  simp only [selected,mem_inter,mem_filter]
  exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨sub h.1,h.2⟩,h.1⟩⟩
end FermatNineWindowBoxes
