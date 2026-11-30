import BinarySeedResidues

/-! A repeated divisor of the binary component gives a bounded odd period,
irrespective of the number of prime factors of the exponent multiplier.
The product of this period with the partner divides the multiplier. -/
namespace FermatGlobalPartnerPeriod
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition

noncomputable def period (y : ℕ) := orderOf (-((2:ZMod y)^16))

theorem constraints {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n)) :
    let e:=period y
    e∣m ∧ y*e∣m ∧ 193 ≤ e ∧ e ≤ 88541 ∧ 192*e∣y-1 ∧ y∣2^(16*e)+1 ∧
    ∀p : ℕ,p.Prime → p∣e → 193 ≤ p := by
  let e:=period y
  change e∣m ∧ y*e∣m ∧ 193 ≤ e ∧ e ≤ 88541 ∧ 192*e∣y-1 ∧ y∣2^(16*e)+1 ∧ _
  obtain ⟨u,um,ne,_,root⟩:=FermatBinaryLiftActual.necessary h (fun _=>FermatBinaryLiftTable.window) bad
  have yp:=((h.repeats y).mp (by simp)).1
  let _ : Fact y.Prime := ⟨yp⟩
  have yl:=h.lower
  have yh:=h.upper
  have ym : y∣m := um ▸ dvd_mul_right _ _
  have full : y∣seed n := by
    have d : u∣m := um ▸ dvd_mul_left _ _
    simpa only [seed,FermatOddSources.shift,add_comm (1:ℕ)] using root.trans (layer h d)
  have bin : y∣2^(16*m)+1 := by simpa only [seed,h.exponent] using full
  have cast := (ZMod.natCast_eq_zero_iff _ _).mpr bin
  push_cast at cast
  have neg : (2:ZMod y)^(16*m) = -1 := eq_neg_of_add_eq_zero_left cast
  have seedPower : (-((2:ZMod y)^16))^m=1 := by rw [h.odd.neg_pow,←pow_mul,neg,neg_neg]
  have em : e∣m := orderOf_dvd_of_pow_eq_one seedPower
  have eu : -((2:ZMod y)^16)≠0 := by intro z; rw [z,zero_pow h.odd.pos.ne'] at seedPower; exact zero_ne_one seedPower
  have ey : e∣y-1 := ZMod.orderOf_dvd_card_sub_one eu
  have ep : 0 < e := Nat.pos_of_dvd_of_pos em h.odd.pos
  have eo:=h.odd.of_dvd_nat em
  have raw : y∣2^(16*e)+1 := by
    have v : (-((2:ZMod y)^16))^e=1 := pow_orderOf_eq_one _
    rw [eo.neg_pow,←pow_mul] at v
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -v
  have non1 : e≠1 := by
    intro z
    have yd : y∣65537 := by simpa [z] using raw
    exact ne ((Nat.prime_dvd_prime_iff_eq yp (by norm_num1)).mp yd)
  have rough (p : ℕ) (pp:p.Prime) (pe:p∣e) := FermatK4First193.least_prime h pp (pe.trans em)
  have emin := (rough _ (Nat.minFac_prime non1) (Nat.minFac_dvd e)).trans (Nat.minFac_le ep)
  have ye : y.Coprime e := yp.coprime_iff_not_dvd.mpr (fun dv=>by
    have := Nat.le_of_dvd (show 0 < y-1 by omega) (dv.trans ey)
    omega)
  have res:=FermatBinaryCongruences.other_residue h yp ne full (fun minor fresh=>FermatMinorityPartnerFree.off h fresh minor)
  have nd3 : ¬3∣e := fun dv=>by have:=rough 3 (by decide) dv; omega
  have cop : (192:ℕ).Coprime e := by
    change (2^6*3 : ℕ).Coprime e
    exact Nat.coprime_mul_iff_left.mpr
      ⟨eo.coprime_two_left.pow_left 6,(by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr nd3⟩
  have div := cop.mul_dvd_of_dvd_of_dvd (by omega : 192∣y-1) ey
  have cap := Nat.le_of_dvd (show 0 < y-1 by omega) div
  exact ⟨em,ye.mul_dvd_of_dvd_of_dvd ym em,emin,by omega,div,raw,rough⟩

end FermatGlobalPartnerPeriod
#print axioms FermatGlobalPartnerPeriod.constraints
