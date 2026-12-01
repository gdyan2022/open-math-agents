import FermatOrdinaryCountMass

/-! A single prime power can intersect only one of the binary power,
its successor, and the ordinary remainder product. Keeping the other
two bounds the product after removal of any one unitary component. -/
namespace FermatErasedComponentLower
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatResidualActual (weight)

private theorem keep {n p g:ℕ} (nz:n≠0) (pm:p∈n.primeFactors)
    (cop:p.Coprime g) (div:g∣n) : g∣∏q∈n.primeFactors.erase p,weight n q := by
  have eq : n=weight n p*(∏q∈n.primeFactors.erase p,weight n q) :=
    (Nat.prod_primeFactors_pow_factorization nz).trans
      (mul_prod_erase n.primeFactors (weight n) pm).symm
  exact (cop.symm.pow_right (n.factorization p)).dvd_of_dvd_mul_left (div.trans (dvd_of_eq eq))

theorem lower {n y m E p:ℕ} (h:Branch n y m) (ne:y≠65537)
    (ey:Even (n.factorization y)) (ez:Even (n.factorization 65537))
    (room:E+38+(roots n y).card≤2*n.factorization 2) (pm:p∈n.primeFactors) :
    2^E < ∏q∈n.primeFactors.erase p,weight n q := by
  let a:=n.factorization 2
  let R:=∏q∈remainder n y,q
  let e:=∑q∈remainder n y,(q+1).factorization 2
  have mass := FermatBinaryPartition.mass h ne ey ez
  change a=37+(roots n y).card+e at mass
  change E+38+(roots n y).card≤2*a at room
  have ap : 0<(2:ℕ)^a := pow_pos (by decide) _
  have seedBig : (2:ℕ)^a < seed n := Nat.lt_succ_self _
  have dy : 2^e ≤ ∏q∈remainder n y,(q+1) := by
    dsimp only [e]
    rw [←prod_pow_eq_pow_sum]
    exact prod_le_prod (fun _ _=>Nat.zero_le _) (fun q _=>
      Nat.le_of_dvd (Nat.succ_pos q) (Nat.ordProj_dvd (q+1) 2))
  have remWeight : 2^e < 2*R := dy.trans_lt (strict_product h ne)
  have lowR : 2^E < 2^a*R := by
    have l : (2:ℕ)^E*2≤2^a*2^e := by
      rw [←pow_succ,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have u:=Nat.mul_lt_mul_of_pos_left remWeight ap
    rw [show 2^a*(2*R)=(2^a*R)*2 by ring] at u
    omega
  have lowS : 2^E < 2^a*seed n := by
    calc 2^E ≤ (2:ℕ)^(a+a) := Nat.pow_le_pow_right (by decide) (by omega)
         _ = 2^a*2^a := pow_add .. 
         _ < 2^a*seed n := Nat.mul_lt_mul_of_pos_left seedBig ap
  have all : 2^a*seed n*coreProduct*R ∣ n := divisor h
  have pp:=Nat.prime_of_mem_primeFactors pm
  have pos : 0<∏q∈n.primeFactors.erase p,weight n q := prod_pos (fun q qm=>
    pow_pos (Nat.prime_of_mem_primeFactors (mem_of_mem_erase qm)).pos _)
  have rc (off:p∉remainder n y):p.Coprime R := by
    apply Nat.Coprime.prod_right
    intro q qm
    exact (Nat.coprime_primes pp (prime (mem_sdiff.mp (mem_filter.mp qm).1).1).1).mpr
      (fun eq=>off (eq ▸ qm))
  by_cases binary:p=2
  · subst p
    have off : 2∉remainder n y := fun h2=>(prime (mem_sdiff.mp (mem_filter.mp h2).1).1).2 rfl
    have seedC : (2:ℕ).Coprime (seed n) := by
      apply Nat.prime_two.coprime_iff_not_dvd.mpr
      have powEven := dvd_pow_self 2 (by omega : a≠0)
      change ¬2∣2^a+1
      omega
    have dv : seed n*R∣n := (show seed n*R∣2^a*seed n*coreProduct*R from
      ⟨2^a*coreProduct,by ring⟩).trans all
    exact (lowR.trans_le (Nat.mul_le_mul_right _ seedBig.le)).trans_le
      (Nat.le_of_dvd pos (keep h.perfect.2.ne' pm (seedC.mul_right (rc off)) dv))
  · have bc : p.Coprime (2^a) := ((Nat.coprime_primes pp Nat.prime_two).mpr binary).pow_right _
    by_cases div:p∣seed n
    · have off:p∉remainder n y := fun inside=>(mem_filter.mp inside).2 div
      have dv : 2^a*R∣n := (show 2^a*R∣2^a*seed n*coreProduct*R from
        ⟨seed n*coreProduct,by ring⟩).trans all
      exact lowR.trans_le (Nat.le_of_dvd pos (keep h.perfect.2.ne' pm (bc.mul_right (rc off)) dv))
    · have dv : 2^a*seed n∣n := (show 2^a*seed n∣2^a*seed n*coreProduct*R from
        ⟨coreProduct*R,by ring⟩).trans all
      exact lowS.trans_le (Nat.le_of_dvd pos
        (keep h.perfect.2.ne' pm (bc.mul_right (pp.coprime_iff_not_dvd.mpr div)) dv))

end FermatErasedComponentLower
#print axioms FermatErasedComponentLower.lower
