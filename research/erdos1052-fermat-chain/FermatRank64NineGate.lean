import BinaryNineWindowSelection

/-! Compatibility with each certified small interval is necessary at every middle-window node. -/
namespace FermatRank64NineGate
open Finset FermatFixedBox FermatNineWindowBoxes FermatFixedPoolActual

theorem excluded {X Y P:Finset ℕ} (coveredX:covered (X∩oldPool)) (h:Bounds X Y P)
    (none:∀i:Fin 9, ¬((boxes i).1 ⊆ P ∧ Y∩oldPool ⊆ (boxes i).2)) : False := by
  obtain ⟨i,hit⟩:=coveredX
  apply none i
  refine ⟨fun _ mem=>h.upper (mem_inter.mp (hit.lower mem)).1,?_⟩
  intro p pm
  exact hit.upper (mem_inter.mpr ⟨h.lower (mem_inter.mp pm).1,(mem_inter.mp pm).2⟩)

end FermatRank64NineGate
#print axioms FermatRank64NineGate.excluded
