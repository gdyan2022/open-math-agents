import FermatFixed8039Cross

/-! Once the period-15 phase has been removed by its 65537 cofactor,
the remaining obstruction at phase 14 is a prime whose successor spends
7 a second time. For the fixed prime 65537 the next three phases are
also excluded by ordinary-target collisions or a residue-two block. -/
namespace FermatFixed8039Higher
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBand7933 FermatFixed8039Phase
open FermatOddSources (shift unique)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 (excluded_residue lift_power_of_two)

private theorem spent {n m p s c:ℕ} (h:Branch n y m)
    (pp:p.Prime) (p2:p≠2) (pz:p≠65537) (py:p≠y) (pc:p≠c)
    (sp:s.Prime) (s2:s≠2) (sz:s≠65537) (sy:s≠y) (sc:s∈core)
    (cp:c.Prime) (c2:c≠2) (cz:c≠65537) (cy:c≠y) (cc:c∈core)
    (old:s∣c+1) (edge:s∣p+1) : ¬p∣n := by
  intro pn
  have pf {r:ℕ} (pr:r.Prime) (d:r∣n):r∈n.primeFactors:=Nat.mem_primeFactors.mpr ⟨pr,d,h.perfect.2.ne'⟩
  have sm:=pf sp (h.known s sc)
  have cm:=pf cp (h.known c cc)
  have pm:=pf pp pn
  exact pc (unique h.perfect sp s2 (simple h sm s2 sy sz) pm cm
    (by simpa only [shift,simple h pm p2 py pz,pow_one,add_comm (1:ℕ)] using edge)
    (by simpa only [shift,simple h cm c2 cy cz,pow_one,add_comm (1:ℕ)] using old))

private theorem p282 : Nat.Prime 282612498433 := by
  apply FermatK4Pocklington.node_sound (a:=7) (fs:=[(2,15),(3,1),(11,1)])
    (accept:=fun q=>decide (q=2 ∨ q=3 ∨ q=11)) ?_ (by decide +kernel)
  intro q _ ok
  rcases of_decide_eq_true ok with rfl|rfl|rfl <;> norm_num1

private theorem p143 : Nat.Prime 14379237889 := by
  apply FermatK4Pocklington.node_sound (a:=2) (fs:=[(191,1),(2131,1)])
    (accept:=fun q=>decide (q=191 ∨ q=2131)) ?_ (by decide +kernel)
  intro q _ ok
  rcases of_decide_eq_true ok with rfl|rfl <;> norm_num1

theorem partner_phase {n m:ℕ} (h:Branch n y m) : 65536∣n.factorization y := by
  have rep:=(h.repeats y).mp (by simp)
  have yn:y∣n:=(dvd_pow_self y (by decide : 2≠0)).trans rep.2.2
  have off:=spent (s:=7) (c:=223) h p282 (by decide) (by decide) (by decide) (by decide)
    (by norm_num1) (by decide) (by decide) (by decide) (by decide)
    (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have cut:=excluded_residue (d:=16384) h.perfect rep.1 yn (by decide) (by decide +kernel) off
  have one:=lift_power_of_two (by decide) (phase h) cut
  exact lift_power_of_two (by decide) one (FermatFixed8039Cross.excludes_middle h)

theorem fixed_phase {n m:ℕ} (h:Branch n y m) : 1024∣n.factorization 65537 := by
  have ord:({65537,y}:Finset ℕ)={y,65537}:=by decide
  have init:=FermatLowDirectPhase.divisible h.perfect (ord ▸ h.repeats) h.lower h.upper (ord ▸ FermatBinaryPartition.base h)
  have rep:=(h.repeats 65537).mp (by simp)
  have zn:65537∣n:=(dvd_pow_self 65537 (by decide : 2≠0)).trans rep.2.2
  have hit {p d:ℕ} (cop:p.Coprime 2) (edge:p∣65537^d+1) (off:¬p∣n) :
      n.factorization 65537%(2*d)≠d:=excluded_residue h.perfect rep.1 zn cop edge off
  have off1:=spent (s:=5) (c:=19) h p143 (by decide) (by decide) (by decide) (by decide)
    (by norm_num1) (by decide) (by decide) (by decide) (by decide)
    (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have off2:=spent (s:=7) (c:=223) h (by norm_num1 : Nat.Prime 70657) (by decide) (by decide) (by decide) (by decide)
    (by norm_num1) (by decide) (by decide) (by decide) (by decide)
    (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have d1:=hit (d:=128) (by decide) (by decide +kernel) off1
  have d2:=hit (p:=2478250459649) (d:=256) (by decide) (by decide +kernel) (minor h (by decide) (by decide))
  have d3:=hit (d:=512) (by decide) (by decide +kernel) off2
  exact lift_power_of_two (by decide) (lift_power_of_two (by decide) (lift_power_of_two (by decide) init d1) d2) d3

end FermatFixed8039Higher
#print axioms FermatFixed8039Higher.partner_phase
#print axioms FermatFixed8039Higher.fixed_phase
