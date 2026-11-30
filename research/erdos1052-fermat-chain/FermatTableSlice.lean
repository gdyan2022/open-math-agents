import BinaryOrderWitnessData

/-! Check a sixteen-entry block after extracting its slice once. -/
namespace FermatTableSlice
theorem checked {α:Type*} {xs ys:List α} {f:α→Bool} {i:ℕ}
    (eq:(xs.drop (16*i)).take 16=ys) (ok:ys.all f=true) :
    FermatBinaryOrderCheck.block xs f i=true:=by
  apply List.all_eq_true.mpr
  intro j jm
  have small:j<16:=List.mem_range.mp jm
  have lookup:ys[j]?=xs[16*i+j]? := by
    rw [←eq,List.getElem?_take_of_lt small,List.getElem?_drop]
  change (xs[16*i+j]?).all f=true
  rw [←lookup]
  cases h:ys[j]? with
  | none => rfl
  | some v => exact List.all_eq_true.mp ok v (List.mem_of_getElem? h)
end FermatTableSlice
#print axioms FermatTableSlice.checked
