import FermatPrimeIndexWindow
import FermatPartnerDivisorFamily

/-! At every divisor of the cofactor the period 8039 also gives a
large prime. Divisors smaller than the partner require separate treatment
only at the trivial cofactor. -/
namespace FermatPeriodDivisorFamily
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatSymbolicMixedRoots
open FermatFixed8039Phase (y)

set_option maxRecDepth 10000 in
theorem period {n u m t s:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n))
    (shape:m=12408108071*t) (dv:s∣t):
    ∃p∈ranked n u (8039*s),10^(40*4^s.primeFactorsList.length)<p:=by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  have mp:=h.odd.pos
  have tp:0<t:=by by_contra! zero; rw [show t=0 by omega,mul_zero] at shape; omega
  have sp:=Nat.pos_of_dvd_of_pos dv tp
  by_cases small:s=1
  · subst s
    simpa [y] using FermatPrimeIndexWindow.period h bad
  have rough (p:ℕ) (pm:p∈s.primeFactorsList):p.Prime ∧ 331≤p:=by
    have pr:=Nat.prime_of_mem_primeFactorsList pm
    exact ⟨pr,FermatMultiplierCofactorGap.least h bad shape pr ((Nat.dvd_of_mem_primeFactorsList pm).trans dv)⟩
  obtain ⟨p,pr,pd⟩:=Nat.exists_prime_and_dvd small
  have low:=FermatMultiplierCofactorGap.least h bad shape pr (pd.trans dv)
  have ps:=Nat.le_of_dvd sp pd
  have big:y<2*(8039*s):=by change 1543489<2*(8039*s); omega
  have part:8039*s∣m:=by rw [shape]; exact Nat.mul_dvd_mul (by decide : (8039:ℕ)∣12408108071) dv
  have pu:(8039:ℕ).Prime:=by norm_num1
  have form:(2*8039).totient=8038:=by
    rw [Nat.totient_mul (by decide : (2:ℕ).Coprime 8039),Nat.totient_two,Nat.totient_prime pu]
  apply FermatPrimitiveMultiplierGrowth.scaled_at (L:=133) (J:=9) (K:=7) (N:=909) (C₀:=14)
    h sp part rough big (by decide) (by decide) _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · rw [form]; decide +kernel
  · rw [FermatSmoothCountArithmetic.count_eq]; decide +kernel

end FermatPeriodDivisorFamily
#print axioms FermatPeriodDivisorFamily.period
