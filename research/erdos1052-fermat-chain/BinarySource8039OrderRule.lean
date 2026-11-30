import BinarySource8039Data
import BinaryLastPeriod

/-! Small-prime divisors of multiplicative orders exclude binary suppliers
through ten to the eighteenth on the remaining fixed-partner branch. -/
namespace FermatSource8039Binary
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open FermatSource8039Window (w)

theorem denied {n y m p t k d b v : ℕ} (h : Branch n y m) (pr : p.Prime) (tp : t.Prime)
    (small : t<193) (eq : p-1=t^k*d) (val : (b:ZMod p)=-((2:ZMod p)^16))
    (run : FermatK4LucasTable.power p b d=(d,v)) (off : (v:ZMod p)≠1) : ¬p∣seed n := by
  intro root
  let _ : Fact p.Prime := ⟨pr⟩
  have bin : p∣2^(16*m)+1 := by simpa only [seed,h.exponent] using root
  have cast:=(ZMod.natCast_eq_zero_iff _ _).mpr bin
  push_cast at cast
  have neg : (2:ZMod p)^(16*m) = -1 := eq_neg_of_add_eq_zero_left cast
  have power : (b:ZMod p)^m=1 := by rw [val,h.odd.neg_pow,←pow_mul,neg,neg_neg]
  let e:=orderOf (b:ZMod p)
  have em : e∣m := orderOf_dvd_of_pow_eq_one power
  have nz : (b:ZMod p)≠0 := by intro z; rw [z,zero_pow h.odd.pos.ne'] at power; exact zero_ne_one power
  have ep : e∣p-1 := ZMod.orderOf_dvd_card_sub_one nz
  have nt : ¬t∣e := fun a=>(not_lt_of_ge (FermatK4First193.least_prime h tp (a.trans em))) small
  have cop : Nat.Coprime e (t^k) := (tp.coprime_iff_not_dvd.mpr nt).symm.pow_right k
  have ed : e∣d := cop.dvd_of_dvd_mul_left (eq ▸ ep)
  have exactPower : (b:ZMod p)^d=1 := orderOf_dvd_iff_pow_eq_one.mp ed
  exact off ((F64ThirtyOne.eval_power run).symm.trans exactPower)
end FermatSource8039Binary
