import BinaryFivePeriods

/-! The two surviving partner exponents are multiples of four. -/
namespace FermatFixedPartnerPhase
open Finset FermatK4MultiplierWindow FermatBand7933
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
  (excluded_residue lift_power_of_two)

private theorem blocked {n y m d q : ℕ} (h : Branch n y m) (qp : q.Prime) (q2 : q≠2)
    (small : q<40423) (miss : q∉core) (cop : q.Coprime 2) (edge : q∣y^d+1) :
    n.factorization y % (2*d) ≠ d := by
  obtain ⟨yp,_,square⟩:=(h.repeats y).mp (by simp)
  have yd := (dvd_pow_self y (by decide : 2≠0)).trans square
  apply excluded_residue h.perfect yp yd cop edge
  intro qd
  exact FermatK4CutoffPrimes.absent h q2 small miss (Nat.mem_primeFactors.mpr ⟨qp,qd,h.perfect.2.ne'⟩)

theorem phase1021 {n m : ℕ} (h : Branch n 784129 m) : 4∣n.factorization 784129 := by
  have s := blocked (d:=1) (q:=4127) h (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t := blocked (d:=2) (q:=13) h (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact lift_power_of_two (by decide) (lift_power_of_two (by decide) (one_dvd _) s) t

theorem phase8039 {n m : ℕ} (h : Branch n 1543489 m) : 4∣n.factorization 1543489 := by
  have s := blocked (d:=1) (q:=13) h (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)
  have t := blocked (d:=2) (q:=53) h (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact lift_power_of_two (by decide) (lift_power_of_two (by decide) (one_dvd _) s) t

end FermatFixedPartnerPhase

#print axioms FermatFixedPartnerPhase.phase1021
#print axioms FermatFixedPartnerPhase.phase8039
