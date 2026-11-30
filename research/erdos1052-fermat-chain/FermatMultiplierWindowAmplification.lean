import FermatMultiplierCofactorGap
import FermatMassThreeWindows

/-! The prime cutoff on each extra multiplier factor gives eight additional
ordinary primes beyond each specified finite window per factor with multiplicity. -/
namespace FermatMultiplierWindowAmplification
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatWindowRankByPrefix
open FermatFixed8039Phase (y)
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933

private theorem scale (t:ℕ):2*(27+8*t+2)≤2^(6+t):=by
  induction t with
  | zero => decide
  | succ t ih =>
    have b:64≤2^(6+t):=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 6≤6+t)
    rw [show 6+(t+1)=(6+t)+1 by omega,pow_succ]
    omega

private theorem amplify (u t:ℕ) (hu:4≤u):(u+t)*256^t≤u*331^t:=by
  induction t with
  | zero => simp
  | succ t ih =>
    have step:(u+(t+1))*256≤(u+t)*331:=by omega
    calc (u+(t+1))*256^(t+1)=((u+(t+1))*256)*256^t:=by rw [pow_succ]; ring
         _ ≤ ((u+t)*331)*256^t:=Nat.mul_le_mul_right _ step
         _ = ((u+t)*256^t)*331:=by ring
         _ ≤ (u*331^t)*331:=Nat.mul_le_mul_right _ ih
         _ = u*331^(t+1):=by rw [pow_succ]; ring

private theorem overhead (t:ℕ):1+t≤331^t:=by
  induction t with
  | zero => decide
  | succ t ih => rw [pow_succ]; omega

theorem bounded {n m W K L J:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (lo:19423≤W) (hi:W≤1000000000000000000) (bits:W≤2^L)
    (labels:(FermatPureWindowDenominator.pure.filter (·≤W)).card≤K) (short:L≤60) (baseJ:J≤27)
    (room:70000+(L*K+6)*2^(J+2)≤3*198529729136) :
    J+8*(m.primeFactorsList.length-2)≤(far n y W).card:=by
  let t:=m.primeFactorsList.length-2
  have a:=FermatMultiplierCofactorGap.growth h bad
  change 198529729136*331^t≤n.factorization 2 at a
  have sub:smallPrimes n y W⊆core∪FermatSource8039Window.w.pool.toFinset:=by
    intro p hp
    obtain ⟨pm,pw⟩:=mem_filter.mp hp
    by_cases mc:p∈core
    · exact mem_union_left _ mc
    · exact mem_union_right _ (List.mem_toFinset.mpr
        (FermatSource8039Window.complete h p (mem_sdiff.mpr ⟨pm,mc⟩) (pw.trans hi)))
  have num:(smallPrimes n y W).card≤1087:=by
    have c:core.card=10:=by decide +kernel
    have s:FermatSource8039Window.w.pool.length≤1077:=by decide +kernel
    have := List.toFinset_card_le FermatSource8039Window.w.pool
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  have ey:Even (n.factorization y):=even_iff_two_dvd.mpr
    ((by decide : 2∣65536).trans (FermatFixed8039Higher.partner_phase h))
  have ez:Even (n.factorization 65537):=even_iff_two_dvd.mpr
    ((by decide : 2∣1024).trans (FermatFixed8039Higher.fixed_phase h))
  have tall:=scale t
  apply FermatWindowRankByMass.reduced (J:=J+8*t) (c:=6+t) h (by decide) ey ez lo
    (FermatPureWindowDenominator.reduced h (by omega) hi labels bits) num bits (by omega)
  have big:(L*K+(6+t))*2^(J+8*t+2)≤((L*K+6)*2^(J+2))*331^t:=by
    calc (L*K+(6+t))*2^(J+8*t+2)=2^(J+2)*((L*K+6+t)*256^t):=by
           rw [show J+8*t+2=(J+2)+8*t by omega,pow_add,pow_mul]; ring
         _ ≤ 2^(J+2)*((L*K+6)*331^t):=Nat.mul_le_mul_left _ (amplify _ _ (by omega))
         _ = ((L*K+6)*2^(J+2))*331^t:=by ring
  have smaller:=(Nat.mul_le_mul_left (L*K+(6+t)) (Nat.sub_le (2^(J+8*t+2)) 1)).trans big
  have left:=overhead t
  have rem:=Nat.mul_le_mul_right (331^t) room
  rw [Nat.add_mul] at rem
  omega

theorem at14 {n u m:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)):
    27+8*(m.primeFactorsList.length-2)≤(far n u 100000000000000).card:=by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  exact bounded (K:=17) (L:=47) h bad (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide)
theorem at3e15 {n u m:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)):
    27+8*(m.primeFactorsList.length-2)≤(far n u 3000000000000000).card:=by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  exact bounded (K:=18) (L:=52) h bad (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide)
theorem at18 {n u m:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)):
    26+8*(m.primeFactorsList.length-2)≤(far n u 1000000000000000000).card:=by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  exact bounded (K:=26) (L:=60) h bad (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide)
end FermatMultiplierWindowAmplification
#print axioms FermatMultiplierWindowAmplification.at14
#print axioms FermatMultiplierWindowAmplification.at3e15
#print axioms FermatMultiplierWindowAmplification.at18
