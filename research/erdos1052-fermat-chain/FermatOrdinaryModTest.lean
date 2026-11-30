import BinaryModularPower

/-! Necessary Fermat tests for the bounded ordinary candidates.
Radix-16 modular exponentiation uses at most 32 digits. -/
namespace FermatOrdinaryModTest
open FermatK4RadixPower

def passes (p:ℕ) : Bool :=
  decide (run p 2 32 (p-1)%p=1) && decide (run p 3 32 (p-1)%p=1)

private theorem one {p a:ℕ} (hp:p.Prime) (nonzero:¬p∣a) (cap:p≤2^128) :
    run p a 32 (p-1)%p=1 := by
  let _ : Fact p.Prime:=⟨hp⟩
  have sz:p-1<16^32:=by
    have eq:(16:ℕ)^32=2^128:=by decide
    have :=hp.two_le
    omega
  have nz:(a:ZMod p)≠0:=fun e=>nonzero ((ZMod.natCast_eq_zero_iff a p).mp e)
  have pow:=(correct p a 32 (p-1) sz).trans (ZMod.pow_card_sub_one_eq_one nz)
  have v:=congrArg ZMod.val pow
  rwa [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp.one_lt] at v

theorem necessary {p:ℕ} (hp:p.Prime) (large:3<p) (cap:p≤2^128) : passes p=true := by
  have no {a:ℕ} (ha:0<a) (lt:a<p) : ¬p∣a:=fun dv=>lt.not_ge (Nat.le_of_dvd ha dv)
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (one hp (no (by decide) (by omega : 2<p)) cap),
    decide_eq_true (one hp (no (by decide) large) cap)⟩

end FermatOrdinaryModTest
#print axioms FermatOrdinaryModTest.necessary
