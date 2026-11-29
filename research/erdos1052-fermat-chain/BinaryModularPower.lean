import Mathlib

/-! Kernel-reducible modular exponentiation with one natural-power primitive per
hex digit. The fixed fuel bounds the exponent and the returned value is certified
only at exponents satisfying that explicit bound. -/
namespace FermatK4RadixPower

def run (n a:ℕ) : ℕ→ℕ→ℕ
  | 0,_ => 1
  | k+1,e => if e=0 then 1 else ((run n a k (e/16))^16*a^(e%16))%n

theorem correct (n a k e:ℕ) (bound:e<16^k) :
    ((run n a k e:ℕ):ZMod n)=(a:ZMod n)^e := by
  induction k generalizing e with
  | zero =>
    have eq : e=0 := by simpa using bound
    simp [eq,run]
  | succ k ih =>
    by_cases zero : e=0
    · simp [zero,run]
    have small : e/16<16^k := (Nat.div_lt_iff_lt_mul (by decide : 0<16)).mpr
      (by simpa only [pow_succ] using bound)
    rw [run,if_neg zero,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,ih (e/16) small,
      ←pow_mul,←pow_add]
    congr 1
    omega

def value (n a e:ℕ) : ℕ := run n a 128 e
abbrev limit : ℕ := 16^128

theorem value_correct {n a e:ℕ} (bound:e<limit) : ((value n a e:ℕ):ZMod n)=(a:ZMod n)^e :=
  correct n a 128 e bound

def divides (q y e:ℕ) : Bool := decide (e<limit ∧ (1+value q y e)%q=0)
theorem divides_sound {q y e:ℕ} (ok:divides q y e=true) : q∣1+y^e := by
  obtain ⟨bound,hit⟩ : e<limit ∧ (1+value q y e)%q=0 := of_decide_eq_true ok
  have lifted := (ZMod.natCast_eq_zero_iff (1+value q y e) q).mpr (Nat.dvd_of_mod_eq_zero hit)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast at lifted ⊢
  rwa [value_correct bound] at lifted

end FermatK4RadixPower
