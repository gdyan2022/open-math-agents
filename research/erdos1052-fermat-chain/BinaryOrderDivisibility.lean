import BinaryRemainingPeriods
import BinaryRadicalCriterion

/-! On the low branch, 122 fixed divisibility tests on the odd multiplier
decide squarefreeness of the binary component for every exponent. -/
namespace FermatRemainingPeriods
open FermatK4MultiplierWindow FermatBinaryPartition FermatGlobalPartnerPeriod

def partner (v : ℕ×ℕ) := 192*v.1*v.2+1
def divisor (v : ℕ×ℕ) := partner v*v.1

private theorem rows : ∀v∈survivors, 1 < partner v ∧
    FermatK4RadixPower.divides (partner v) 2 (16*v.1)=true := by decide +kernel

theorem of_divisor {n y m : ℕ} (h : Branch n y m) {v : ℕ×ℕ}
    (hv : v∈survivors) (hm : divisor v∣m) : ¬Squarefree (seed n) := by
  obtain ⟨large,check⟩:=rows v hv
  have root : partner v∣2^(16*v.1)+1 := by
    simpa only [add_comm (1:ℕ)] using FermatK4RadixPower.divides_sound check
  have em : v.1∣m := (dvd_mul_left _ (partner v)).trans hm
  have ym : partner v∣m := (dvd_mul_right _ v.1).trans hm
  have sub : partner v∣seed n := by
    simpa only [seed,FermatOddSources.shift,add_comm (1:ℕ)] using
      root.trans (FermatK4CutoffPrimes.layer h em)
  have ya : partner v∣n.factorization 2 := h.exponent ▸ ym.trans (dvd_mul_left m 16)
  intro sf
  have cop:Nat.gcd (n.factorization 2) (seed n)=1 := (FermatBinaryRadical.squarefree_iff h).mp sf
  have one:=Nat.dvd_gcd ya sub
  rw [cop,Nat.dvd_one] at one
  omega

theorem exists_divisor_iff {n y m : ℕ} (h : Branch n y m) :
    (∃v∈survivors, divisor v∣m) ↔ ¬Squarefree (seed n) := by
  constructor
  · rintro ⟨v,hv,hm⟩
    exact of_divisor h hv hm
  · intro bad
    obtain ⟨k,mem,shape,dm,_⟩:=finite h bad
    exact ⟨(period y,k),mem,by simpa only [divisor,partner,Prod.fst,Prod.snd,←shape] using dm⟩

def ramified (m : ℕ) : Bool := survivors.any fun v=>decide (divisor v∣m)

theorem ramified_iff {n y m : ℕ} (h : Branch n y m) :
    ramified m=true ↔ ¬Squarefree (seed n) := by
  simpa only [ramified,List.any_eq_true,decide_eq_true_eq] using exists_divisor_iff h

end FermatRemainingPeriods
