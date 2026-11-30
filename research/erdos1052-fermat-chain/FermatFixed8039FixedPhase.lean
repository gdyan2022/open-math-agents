import FermatFixed8039Higher

/-! Additional phases of the exponent on 65537 at partner 1543489.
The phase at 1024 uses two ordinary successor steps to the absent 11.
The phases 32768 and 131072 are given separately, independent of any
restriction on the intervening phases. -/
namespace FermatFixed8039FixedPhase
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatFixed8039Phase FermatBand7933
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 (excluded_residue lift_power_of_two)

private theorem p341 : Nat.Prime 341114881 := by
  apply FermatK4Pocklington.node_sound (a:=11) (fs:=[(2,16)])
    (accept:=fun q=>decide (q=2)) ?_ (by decide +kernel)
  intro q _ ok
  obtain rfl:=of_decide_eq_true ok
  exact Nat.prime_two

private theorem p170 : Nat.Prime 170557441 := by
  apply FermatK4Pocklington.node_sound (a:=7) (fs:=[(2,15)])
    (accept:=fun q=>decide (q=2)) ?_ (by decide +kernel)
  intro q _ ok
  obtain rfl:=of_decide_eq_true ok
  exact Nat.prime_two

private theorem p786 : Nat.Prime 786433 := by
  apply FermatK4Pocklington.node_sound (a:=5) (fs:=[(2,18)])
    (accept:=fun q=>decide (q=2)) ?_ (by decide +kernel)
  intro q _ ok
  obtain rfl:=of_decide_eq_true ok
  exact Nat.prime_two

theorem phases {n m:ℕ} (h:Branch n y m) :
    8192∣n.factorization 65537 ∧ n.factorization 65537%65536≠32768 ∧
      n.factorization 65537%262144≠131072 := by
  have rep:=(h.repeats 65537).mp (by simp)
  have zd:65537∣n:=(dvd_pow_self 65537 (by decide : 2≠0)).trans rep.2.2
  have hit {p d:ℕ} (cop:p.Coprime 2) (edge:p∣65537^d+1) (off:¬p∣n) :
      n.factorization 65537%(2*d)≠d:=excluded_residue h.perfect rep.1 zd cop edge off
  have no11:11∉n.primeFactors:=absent h (by decide) (by decide) (by decide)
  have chain {p q:ℕ} (pp:p.Prime) (p2:p≠2) (py:p≠y) (pz:p≠65537)
      (qp:q.Prime) (q2:q≠2) (edge:q∣p+1) (off:q∉n.primeFactors):p∉n.primeFactors:=
    fun pm=>off (step h pm p2 py pz qp q2 edge)
  have off1:=chain p341 (by decide) (by decide) (by decide) p170 (by decide) (by decide)
    (chain p170 (by decide) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no11)
  have off2:=chain p786 (by decide) (by decide) (by decide) (by norm_num1) (by decide) (by decide) no11
  have off {p:ℕ} (pp:p.Prime) (no:p∉n.primeFactors):¬p∣n:=fun pn=>no (Nat.mem_primeFactors.mpr ⟨pp,pn,h.perfect.2.ne'⟩)
  have b10:=hit (d:=1024) (by decide) (by decide +kernel) (off p341 off1)
  have b11:=hit (p:=730882049) (d:=2048) (by decide) (by decide +kernel) (minor h (by decide) (by decide))
  have b12:=hit (p:=4513793) (d:=4096) (by decide) (by decide +kernel) (minor h (by decide) (by decide))
  have b15:=hit (p:=3604481) (d:=32768) (by decide) (by decide +kernel) (minor h (by decide) (by decide))
  have b17:=hit (d:=131072) (by decide) (by decide +kernel) (off p786 off2)
  exact ⟨lift_power_of_two (by decide) (lift_power_of_two (by decide)
    (lift_power_of_two (by decide) (FermatFixed8039Higher.fixed_phase h) b10) b11) b12,b15,b17⟩

end FermatFixed8039FixedPhase
#print axioms FermatFixed8039FixedPhase.phases
