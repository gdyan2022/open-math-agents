import BinaryFixedPartnerPhase
import BinaryMultiplierPrimes

/-! Successive dyadic phases of the exponent of the fixed partner 1543489.
For each forbidden phase a divisor of the corresponding plus-power is either
in the small-prime gap, has a forbidden factor 2 modulo 3, or is an ordinary
prime whose successor consumes the simple target 5 already supplied by 19.
Primality of the two large ordinary targets uses the partial-order verifier. -/
namespace FermatFixed8039Phase
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBand7933 FermatActualExterior
open FermatOddSources (shift unique)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
  (excluded_residue lift_power_of_two)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

def y : ℕ := 1543489

theorem minor {n m b:ℕ} (h:Branch n y m) (er:b%3=2)
    (cop:b.Coprime (2*5*65537*y)) : ¬b∣n := by
  intro bn
  obtain ⟨r,rp,rb,rr⟩:=exists_prime_mod3 b er
  have avoid {v:ℕ} (vd:v∣2*5*65537*y) : r≠v:=by
    rintro rfl
    exact rp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd rb vd)
  have nt:=avoid (by decide : 2∣2*5*65537*y)
  have nf:=avoid (by decide : 5∣2*5*65537*y)
  have nz:=avoid (by decide : 65537∣2*5*65537*y)
  have ny:=avoid (by decide : y∣2*5*65537*y)
  have ro:r∈ordinary n {65537,y}:=mem_filter.mpr ⟨mem_erase.mpr ⟨nt,
    Nat.mem_primeFactors.mpr ⟨rp,rb.trans bn,h.perfect.2.ne'⟩⟩,by simp [nz,ny]⟩
  have floor:∀q∈({65537,y}:Finset ℕ),25000 ≤ q:=by decide
  obtain ⟨_,gap,res⟩:=FermatTwoEven7933.ordinary_data h.perfect h.repeats floor h.known h.gap
  by_cases small:r<49468
  · have only:∀v∈core,v%3=2 → v=5:=by decide
    exact nf (only r (gap _ ro small) rr)
  · have := res r ro (by omega)
    omega

private theorem spent {n m q:ℕ} (h:Branch n y m) (qp:q.Prime)
    (q2:q≠2) (qz:q≠65537) (qy:q≠y) (q19:q≠19) (edge:5∣q+1) : ¬q∣n := by
  intro qn
  have pf {r:ℕ} (pr:r.Prime) (d:r∣n):r∈n.primeFactors:=Nat.mem_primeFactors.mpr ⟨pr,d,h.perfect.2.ne'⟩
  have m5:=pf (by decide : Nat.Prime 5) (h.known _ (by decide))
  have m19:=pf (by decide : Nat.Prime 19) (h.known _ (by decide))
  have mq:=pf qp qn
  apply q19
  apply unique h.perfect (by decide : Nat.Prime 5) (by decide) (simple h m5 (by decide) (by decide) (by decide)) mq m19
  · simpa only [shift,simple h mq q2 qy qz,pow_one,add_comm (1:ℕ)] using edge
  · simpa only [shift,simple h m19 (by decide) (by decide) (by decide),pow_one,add_comm (1:ℕ)]
      using (by decide : 5∣19+1)

private theorem p158 : Nat.Prime 158423809 := by
  apply FermatK4Pocklington.node_sound (a:=2) (fs:=[(206281,1)])
    (accept:=fun q=>decide (q=206281)) ?_ (by decide +kernel)
  intro q _ ok
  obtain rfl:=of_decide_eq_true ok
  norm_num1

private theorem p621 : Nat.Prime 621047809 := by
  apply FermatK4Pocklington.node_sound (a:=11) (fs:=[(2,12),(991,1)])
    (accept:=fun q=>decide (q=2 ∨ q=991)) ?_ (by decide +kernel)
  intro q _ ok
  rcases of_decide_eq_true ok with rfl|rfl <;> norm_num1

theorem phase {n m:ℕ} (h:Branch n y m) : 16384∣n.factorization y := by
  have rep:=(h.repeats y).mp (by simp)
  have yn: y∣n:=(dvd_pow_self y (by decide : 2≠0)).trans rep.2.2
  have hit {s d:ℕ} (cop:s.Coprime 2) (edge:s∣y^d+1) (off:¬s∣n) :
      n.factorization y%(2*d)≠d:=excluded_residue h.perfect rep.1 yn cop edge off
  have low {s:ℕ} (pr:s.Prime) (n2:s≠2) (sm:s<40423) (no:s∉core) : ¬s∣n:=fun sn=>
    absent h n2 sm no (Nat.mem_primeFactors.mpr ⟨pr,sn,h.perfect.2.ne'⟩)
  have a2:=FermatFixedPartnerPhase.phase8039 h
  have h2:=hit (s:=17) (d:=4) (by decide) (by decide +kernel) (low (by norm_num1) (by decide) (by decide) (by decide))
  have a3:=lift_power_of_two (by decide) a2 h2
  have h3:=hit (s:=2417) (d:=8) (by decide) (by decide +kernel) (low (by norm_num1) (by decide) (by decide) (by decide))
  have a4:=lift_power_of_two (by decide) a3 h3
  have h4:=hit (s:=74561) (d:=16) (by decide) (by decide +kernel) (minor h (by decide) (by decide))
  have a5:=lift_power_of_two (by decide) a4 h4
  have h5:=hit (s:=193) (d:=32) (by decide) (by decide +kernel) (low (by norm_num1) (by decide) (by decide) (by decide))
  have a6:=lift_power_of_two (by decide) a5 h5
  have h6:=hit (s:=158423809) (d:=64) (by decide) (by decide +kernel) (spent h p158 (by decide) (by decide) (by decide) (by decide) (by decide))
  have a7:=lift_power_of_two (by decide) a6 h6
  have h7:=hit (s:=257) (d:=128) (by decide) (by decide +kernel) (low (by norm_num1) (by decide) (by decide) (by decide))
  have a8:=lift_power_of_two (by decide) a7 h7
  have h8:=hit (s:=36353) (d:=256) (by decide) (by decide +kernel) (low (by norm_num1) (by decide) (by decide) (by decide))
  have a9:=lift_power_of_two (by decide) a8 h8
  have h9:=hit (s:=59393) (d:=512) (by decide) (by decide +kernel) (minor h (by decide) (by decide))
  have a10:=lift_power_of_two (by decide) a9 h9
  have h10:=hit (s:=147946436609) (d:=1024) (by decide) (by decide +kernel) (minor h (by decide) (by decide))
  have a11:=lift_power_of_two (by decide) a10 h10
  have h11:=hit (s:=621047809) (d:=2048) (by decide) (by decide +kernel) (spent h p621 (by decide) (by decide) (by decide) (by decide) (by decide))
  have a12:=lift_power_of_two (by decide) a11 h11
  have h12:=hit (s:=40961) (d:=4096) (by decide) (by decide +kernel) (minor h (by decide) (by decide))
  have a13:=lift_power_of_two (by decide) a12 h12
  have h13:=hit (s:=1589249) (d:=8192) (by decide) (by decide +kernel) (minor h (by decide) (by decide))
  have a14:=lift_power_of_two (by decide) a13 h13
  exact a14

end FermatFixed8039Phase
#print axioms FermatFixed8039Phase.phase
