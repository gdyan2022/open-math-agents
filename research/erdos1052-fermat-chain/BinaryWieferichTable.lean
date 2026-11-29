import BinaryModularPower

/-! Small independently replayable blocks for testing the base-two
Wieferich congruence on the progression p=1 modulo 32. -/
namespace FermatBinaryLiftTable

def cell (i:ℕ) : Bool :=
  let p:=32*(1264+i)+1
  let r:=FermatK4RadixPower.run (p^2) 2 7 (p-1)
  decide (r%(p^2)≠1%(p^2))

def row (i:ℕ) : Bool := (List.range 64).all (fun j=>cell (64*i+j))

def block (i:ℕ) : Bool := (List.range 64).all (fun j=>row (64*i+j))

theorem reflect {i:ℕ} (h:cell i=true) (ub:32*(1264+i)<16^7) :
    let p:=32*(1264+i)+1
    ¬(2^(p-1) ≡ 1 [MOD p^2]) := by
  let p:=32*(1264+i)+1
  let r:=FermatK4RadixPower.run (p^2) 2 7 (p-1)
  change decide (r%(p^2)≠1%(p^2))=true at h
  change ¬(2^(p-1) ≡ 1 [MOD p^2])
  intro bad
  have hp:p-1<16^7:=by simpa only [p,Nat.add_sub_cancel] using ub
  have z:(r:ZMod (p^2))=(2:ZMod (p^2))^(p-1):=FermatK4RadixPower.correct _ _ _ _ hp
  have o:((2^(p-1):ℕ):ZMod (p^2))=1:=(ZMod.natCast_eq_natCast_iff _ _ _).mpr bad
  push_cast at o
  exact (of_decide_eq_true h) ((ZMod.natCast_eq_natCast_iff r 1 _).mp (z.trans o))

end FermatBinaryLiftTable
