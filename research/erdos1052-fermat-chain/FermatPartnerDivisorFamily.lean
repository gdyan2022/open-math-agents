import FermatPrimitiveDivisorCount
import FermatMultiplierPeriodValuation

/-! The two families of signed orders, one divisible by 8039 and one
coprime to it, give disjoint sets of distant prime factors. -/
namespace FermatPartnerDivisorFamily
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatSymbolicMixedRoots
open FermatFixed8039Phase (y)
open FermatFixed8039BinaryBlocks (rank)

set_option maxRecDepth 8000 in
set_option exponentiation.threshold 600 in
theorem partner {n u m t s:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n))
    (shape:m=12408108071*t) (div:s∣t):
    ∃p∈ranked n u (1543489*s),10^(162*4^s.primeFactorsList.length)<p:=by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  have mp:=h.odd.pos
  have tp:0<t:=by by_contra! zero; rw [show t=0 by omega,mul_zero] at shape; omega
  have sp:=Nat.pos_of_dvd_of_pos div tp
  have part:y*s∣m:=(Nat.mul_dvd_mul_left y div).trans (by
    rw [shape]; exact Nat.mul_dvd_mul (by decide : y∣12408108071) (dvd_refl t))
  have rough (p:ℕ) (pm:p∈s.primeFactorsList):p.Prime ∧ 331≤p:=by
    have pr:=Nat.prime_of_mem_primeFactorsList pm
    exact ⟨pr,FermatMultiplierCofactorGap.least h bad shape pr ((Nat.dvd_of_mem_primeFactorsList pm).trans div)⟩
  have yp:y.Prime:=by change Nat.Prime 1543489; norm_num1
  have form:(2*y).totient=y-1:=by
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr (by decide : Odd y)),Nat.totient_two,Nat.totient_prime yp,one_mul]
  apply FermatPrimitiveMultiplierGrowth.scaled (B:=y) (L:=539) (J:=34) (K:=27) (N:=45221) (C₀:=22)
    h sp part rough (by decide) (by decide) (by decide) _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [form]; decide +kernel
  · rw [FermatSmoothCountArithmetic.count_eq]; decide +kernel

theorem absent {n u m t:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n))
    (shape:m=12408108071*t):¬8039∣t:=by
  have once:=FermatMultiplierPeriodValuation.once h bad
  have pr:(8039:ℕ).Prime:=by norm_num1
  intro hit
  have square:8039^2∣m:=by
    rw [shape,pow_two]
    exact Nat.mul_dvd_mul (by decide : (8039:ℕ)∣12408108071) hit
  have two : 2 ≤ m.factorization 8039:=(pr.pow_dvd_iff_le_factorization h.odd.pos.ne').mp square
  omega

theorem separate {n u m t a b:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n))
    (shape:m=12408108071*t) (dv:b∣t):12408108071*a≠1543489*b:=by
  intro eq
  have r:(8039:ℕ)∣1543489*b:=eq ▸ dvd_mul_of_dvd_left (by decide : (8039:ℕ)∣12408108071) a
  exact absent h bad shape (((by decide +kernel : (8039:ℕ).Coprime 1543489).dvd_of_dvd_mul_left r).trans dv)

end FermatPartnerDivisorFamily
#print axioms FermatPartnerDivisorFamily.partner
#print axioms FermatPartnerDivisorFamily.absent
#print axioms FermatPartnerDivisorFamily.separate
