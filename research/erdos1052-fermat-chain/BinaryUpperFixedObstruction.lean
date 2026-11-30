import FermatFixed8039SourceRows

/-! A requirement at the next fixed-prime source forces a forbidden
joint odd and dyadic phase of the exponent of 65537. -/
namespace FermatUpperSource8039
open FermatFixed8039Phase (y)
open FermatK4MultiplierWindow FermatOddSources FermatK4LucasTable
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 (excluded_residue)
theorem odd_order {q x d s b v : ℕ} (sp:s.Prime) (even:Even b)
    (run:power q x b = (b,v)) (ne:(v:ZMod q)≠1)
    (close:power q x (b*s)=(b*s,1)) (hit:q∣x^d+1) : s∣d := by
  let w:ZMod q:=(x:ZMod q)^b
  have nz : w≠1 := by simpa only [w,F64ThirtyOne.eval_power run] using ne
  have endp : w^s=1 := by dsimp only [w]; rw [←pow_mul,F64ThirtyOne.eval_power close,Nat.cast_one]
  letI : Fact s.Prime := ⟨sp⟩
  have per : orderOf w=s := by simpa only [zero_add,pow_one] using (orderOf_eq_prime_pow (p:=s) (n:=0) (by simpa using nz) (by simpa using endp))
  have neg : (x:ZMod q)^d = -1 := eq_neg_of_add_eq_zero_left
    (by simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ _).mpr hit)
  have done : w^d=1 := by dsimp only [w]; rw [←pow_mul,Nat.mul_comm b d,pow_mul,neg]; exact even.neg_one_pow
  exact per ▸ orderOf_dvd_of_pow_eq_one done

private theorem divides_shift {q x d v:ℕ} (run:power q x d=(d,v)) (finish:(v:ZMod q)+1=0) : q∣x^d+1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one,F64ThirtyOne.eval_power run]
  exact finish

set_option maxRecDepth 8192 in
theorem fixed {n m : ℕ} (h : Branch n y m) : ¬27153291655592804353∣shift n 65537 := by
  intro hit
  let e:=n.factorization 65537
  have r : 27153291655592804353∣65537^e+1 := by simpa only [shift,add_comm (1:ℕ),e] using hit
  have dy:=FermatFixed8039SourceRows.half_order (j:=19) (h:=8631798952609) (by decide) (by decide) (by decide +kernel) r
  have sev:=odd_order (s:=7) (b:=1293013888361562112) (v:=1642530538467816108) (by norm_num1) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) r
  change 1048576∣e+524288 at dy
  have shifted : 1048576∣e+3670016 := by
    rw [show e+3670016=(e+524288)+3145728 by omega]
    exact dvd_add dy (by decide)
  have joined : 7340032∣e+3670016 := (by decide : Nat.Coprime 7 1048576).mul_dvd_of_dvd_of_dvd (dvd_add sev (by decide)) shifted
  have phase : e%(2*3670016)=3670016 := by clear dy sev shifted; omega
  have rep:=(h.repeats 65537).mp (by simp)
  have zd : 65537∣n := (dvd_pow_self _ (by decide : 2≠0)).trans rep.2.2
  apply excluded_residue (q:=7340033) (d:=3670016) h.perfect rep.1 zd (by decide) _ (FermatFixed8039Phase.minor h (by decide) (by decide)) phase
  exact divides_shift (v:=7340032) (by decide +kernel) (by decide +kernel)
end FermatUpperSource8039
