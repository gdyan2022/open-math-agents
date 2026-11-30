import FermatSevenMultiplierWindow

/-! Divisor and full-multiplier forms of the two seven-sieved cutoffs. -/
namespace FermatSevenDivisorFamily
open FermatK4MultiplierWindow FermatBinaryPartition FermatSymbolicMixedRoots
open FermatFixed8039Phase (y)

theorem both {n u m t s:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n))
    (shape:m=12408108071*t) (div:s∣t):
    (∃p∈ranked n u (12408108071*s),10^(1648*4^s.primeFactorsList.length)<p) ∧
    (∃p∈ranked n u (1543489*s),10^(167*4^s.primeFactorsList.length)<p):=by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  have mp:=h.odd.pos
  have tp:0<t:=by by_contra! zero; rw [show t=0 by omega,mul_zero] at shape; omega
  have sp:=Nat.pos_of_dvd_of_pos div tp
  have rough (p:ℕ) (pm:p∈s.primeFactorsList):p.Prime ∧ 331≤p:=by
    have pp:=Nat.prime_of_mem_primeFactorsList pm
    exact ⟨pp,FermatMultiplierCofactorGap.least h bad shape pp ((Nat.dvd_of_mem_primeFactorsList pm).trans div)⟩
  have mixed:12408108071*s∣m:=shape ▸ Nat.mul_dvd_mul_left _ div
  have small:y*s∣m:=shape ▸ Nat.mul_dvd_mul (by decide : y∣12408108071) div
  exact ⟨FermatSevenMultiplierWindow.mixed h sp mixed rough,FermatSevenMultiplierWindow.partner h sp small rough⟩

theorem full {n u m:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)):
    ∃p∈ranked n u m,10^(1648*4^(m.primeFactorsList.length-2))<p:=by
  obtain ⟨t,shape,_,_,count⟩:=FermatLastBinaryPeriod.decomposition h bad
  have got:=(both h bad shape (dvd_refl t)).1
  rwa [←shape,show t.primeFactorsList.length=m.primeFactorsList.length-2 by omega] at got

end FermatSevenDivisorFamily
#print axioms FermatSevenDivisorFamily.both
#print axioms FermatSevenDivisorFamily.full
