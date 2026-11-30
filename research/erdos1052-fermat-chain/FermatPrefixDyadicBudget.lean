import FermatDyadicMass18
import FermatSmoothCountArithmetic

/-! The dyadic part of the prefix numerator survives every cancellation,
since all ordinary denominator primes are odd. -/
namespace FermatPrefixDyadicBudget
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open FermatAdaptiveSeparation FermatResidualActual FermatWindowRankByPrefix
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933

theorem bound {n y m N d K:ℕ} {F:Finset ℕ} (h:Branch n y m) (sub:F⊆ordinary n {65537,y})
    (dp:0<d) (cap:d≤2^K) (eq:(∏p∈F,unit p)=ratio N d):
    (∑p∈F,(p+1).factorization 2)≤K+1:=by
  have pos:∀p∈F,0<p:=fun _ hp=>(prime (sub hp)).1.pos
  have op:0<∏p∈F,p:=prod_pos pos
  have ep:0<∏p∈F,(p+1):=prod_pos (fun p _=>Nat.succ_pos p)
  have frac:(∏p∈F,unit p)=((∏p∈F,(p+1):ℕ):ℚ)/((∏p∈F,p:ℕ):ℚ):=by
    push_cast
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p mp
    have pn:(p:ℚ)≠0:=by exact_mod_cast (pos p mp).ne'
    simp only [unit]; field_simp
  have cross:(∏p∈F,(p+1))*d=N*(∏p∈F,p):=by
    rw [frac,ratio] at eq
    exact_mod_cast ((div_eq_div_iff (by exact_mod_cast op.ne') (by exact_mod_cast dp.ne')).mp eq)
  have np:0<N:=by by_contra! z; have :=Nat.mul_pos ep dp; simp [show N=0 by omega] at cross; omega
  have dv:2^(∑p∈F,(p+1).factorization 2)∣∏p∈F,(p+1):=by
    rw [←Finset.prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ (fun p _=>Nat.ordProj_dvd _ _)
  have cop:(2:ℕ).Coprime (∏p∈F,p):=Nat.coprime_prod_right_iff.mpr
    (fun p hp=>(Nat.coprime_primes Nat.prime_two (prime (sub hp)).1).mpr (Ne.symm (prime (sub hp)).2))
  have divN:2^(∑p∈F,(p+1).factorization 2)∣N:=(cop.pow_left _).dvd_of_dvd_mul_right
    (cross ▸ (dvd_mul_of_dvd_left dv d))
  obtain ⟨_,_,_,balance⟩:=FermatPrefixComponent.prepare (R:=(ordinary n {65537,y}).card+3)
    h F sub (le_refl _) (by omega) eq
  have one:(1:ℚ)≤∏p∈n.primeFactors\F,unit (weight n p):=one_le_prod (fun p _=>by
    unfold unit
    have nn:(0:ℚ)≤1/(weight n p:ℚ):=by positivity
    linarith)
  have zp:0≤ratio N d:=by unfold ratio; positivity
  have upper:ratio N d≤2:=by
    calc ratio N d=ratio N d*1:=(mul_one _).symm
         _≤ratio N d*(∏p∈n.primeFactors\F,unit (weight n p)):=mul_le_mul_of_nonneg_left one zp
         _=2:=balance
  have num:N≤2*d:=by
    unfold ratio at upper
    exact_mod_cast ((div_le_iff₀ (by exact_mod_cast dp : (0:ℚ)<d)).mp upper)
  apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
  rw [pow_succ,mul_comm _ 2]
  exact (Nat.le_of_dvd np divN).trans (num.trans (Nat.mul_le_mul_left _ cap))
end FermatPrefixDyadicBudget
#print axioms FermatPrefixDyadicBudget.bound
