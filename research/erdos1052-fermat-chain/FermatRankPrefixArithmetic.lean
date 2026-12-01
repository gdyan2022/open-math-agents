import FermatErasedOrdinaryMass

/-! Integer cross products certify the exact abundance of an ordinary prefix.
This avoids reducing a rational product after every selected factor. -/
namespace FermatRankPrefixArithmetic
open Finset
open FermatNextOrdinaryState (knownSet)
open FermatAdaptiveSeparation (ratio unit)

theorem value {xs : List ℕ} {N d:ℕ} (den:0<d)
    (raw:0<∏p∈knownSet xs,p)
    (eq:(∏p∈knownSet xs,p)*N=(∏p∈knownSet xs,(p+1))*d) :
    (∏p∈knownSet xs,unit p)=ratio N d := by
  let F:=knownSet xs
  have pos (p:ℕ) (hp:p∈F):0<p:=by
    by_contra! z
    have zero:p=0:=by omega
    have e:(∏t∈F,t)=0:=prod_eq_zero hp zero
    exact raw.ne' e
  have form (p:ℕ) (hp:p∈F):unit p=((p+1:ℕ):ℚ)/(p:ℚ):=by
    have pp : (p:ℚ)≠0:=by exact_mod_cast (pos p hp).ne'
    simp only [unit,Nat.cast_add,Nat.cast_one]
    field_simp
  change (∏p∈F,unit p)=ratio N d
  rw [prod_congr rfl form,prod_div_distrib,←Nat.cast_prod,←Nat.cast_prod]
  apply (div_eq_div_iff (by exact_mod_cast raw.ne') (by exact_mod_cast den.ne')).mpr
  exact_mod_cast eq.symm.trans (Nat.mul_comm _ _)

end FermatRankPrefixArithmetic
#print axioms FermatRankPrefixArithmetic.value
