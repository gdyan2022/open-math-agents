import BinaryPartnerPeriodStructure
import BinaryPartnerPeriodWindow

/-! Every non-squarefree binary component has a partner whose exact
odd period and residue index occur in the list of 425 numerical pairs.
No bound on the exponent multiplier is needed. -/
namespace FermatGlobalPartnerPeriod
open FermatK4MultiplierWindow FermatBinaryPartition

theorem finite {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n)) :
    ∃k : ℕ, (period y,k)∈FermatGlobalPeriodTable.pairs ∧
      y=192*period y*k+1 ∧ y*period y∣m ∧ y∣2^(16*period y)+1 := by
  obtain ⟨_,prod,el,eh,div,hit,rough⟩:=constraints h bad
  obtain ⟨k,hk⟩:=div
  have yl:=h.lower
  have shape : y=192*period y*k+1 := by omega
  exact ⟨k,FermatGlobalPeriodTable.window el eh rough shape yl h.upper hit,shape,prod,hit⟩

def semiprimePairs : List (ℕ×ℕ) := FermatGlobalPeriodTable.pairs.filter fun v=>
  decide (v.1≠43931 ∧ v.1≠68269 ∧ v.1≠68461)

theorem semiprime_size : semiprimePairs.length=422 := by decide +kernel

private theorem two_factors {p q y e : ℕ} (pp : p.Prime) (qp : q.Prime) (yp : y.Prime)
    (en : e≠1) (dv : y*e∣p*q) : e.Prime ∧ p*q=y*e := by
  have yd : y∣p*q := (dvd_mul_right y e).trans dv
  have finish {v : ℕ} (vp : v.Prime) (h : p*q=y*v) : e.Prime ∧ p*q=y*e := by
    rw [h] at dv
    have de:=Nat.dvd_of_mul_dvd_mul_left yp.pos dv
    have eq : e=v := ((Nat.dvd_prime vp).mp de).resolve_left en
    exact ⟨by simpa only [eq] using vp,by simpa only [eq] using h⟩
  rcases yp.dvd_mul.mp yd with d|d
  · exact finish qp (by rw [(Nat.prime_dvd_prime_iff_eq yp pp).mp d])
  · exact finish pp (by rw [(Nat.prime_dvd_prime_iff_eq yp qp).mp d,mul_comm])

private theorem caps : ∀v∈semiprimePairs, 16*(192*v.1*v.2+1)*v.1 ≤ 23774973503056 :=
  by decide +kernel

theorem semiprime {n y m p q : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n))
    (hm : m=p*q) (pp : p.Prime) (qp : q.Prime) :
    (period y).Prime ∧ m=y*period y ∧ n.factorization 2 ≤ 23774973503056 ∧
      ∃k : ℕ, (period y,k)∈semiprimePairs ∧ y=192*period y*k+1 := by
  obtain ⟨k,mem,shape,ym,_⟩:=finite h bad
  obtain ⟨_,_,el,_⟩:=constraints h bad
  obtain ⟨ep,matchProd⟩:=two_factors pp qp ((h.repeats y).mp (by simp)).1 (by omega) (hm ▸ ym)
  have matchM:=hm.trans matchProd
  have n1 : period y≠43931 := fun eq=>(Nat.not_prime_of_mul_eq (by decide : 197*223=43931) (by decide) (by decide)) (eq ▸ ep)
  have n2 : period y≠68269 := fun eq=>(Nat.not_prime_of_mul_eq (by decide : 233*293=68269) (by decide) (by decide)) (eq ▸ ep)
  have n3 : period y≠68461 := fun eq=>(Nat.not_prime_of_mul_eq (by decide : 223*307=68461) (by decide) (by decide)) (eq ▸ ep)
  have present : (period y,k)∈semiprimePairs :=
    List.mem_filter.mpr ⟨mem,decide_eq_true ⟨n1,n2,n3⟩⟩
  have cap:=caps _ present
  change 16*(192*period y*k+1)*period y ≤ _ at cap
  rw [←shape,mul_assoc,←matchM,←h.exponent] at cap
  exact ⟨ep,matchM,cap,k,present,shape⟩

end FermatGlobalPartnerPeriod
#print axioms FermatGlobalPartnerPeriod.finite
#print axioms FermatGlobalPartnerPeriod.semiprime
