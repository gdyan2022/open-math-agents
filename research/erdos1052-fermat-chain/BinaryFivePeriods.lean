import BinarySixPeriods

/-! At the partner 2366017 only one dyadic scale can supply a prime.
Including that required ordinary prime in the abundance product rules
out the remaining interval for the forty-three canonical options. -/
namespace FermatPeriod12323
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open FermatDyadicPredecessor (options budget branch_window)
open FermatWeightedDyadic (scales)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052 (aboveWeightWindow belowWeightWindow)

private def composite (x : ℕ) (ds : List ℕ) :=
  ds.any (fun d=>decide (1<d ∧ d<x ∧ d∣x))

private theorem notPrime {x : ℕ} {ds : List ℕ} (hit : composite x ds=true) : ¬x.Prime := by
  intro pr
  obtain ⟨d,_,check⟩:=List.any_eq_true.mp hit
  obtain ⟨dl,dh,dv⟩:=of_decide_eq_true check
  rcases (Nat.dvd_prime pr).mp dv with one|all <;> omega

private theorem cover (s : ℕ) (hs : s∈scales) (pr : (s*2366017-1).Prime) : s∈({2}:Finset ℕ) := by
  have test : ∀k∈scales, k=2 ∨ composite (k*2366017-1) [2,3,5,17,4111] =true := by decide +kernel
  rcases test s hs with eq|bad
  · simpa only [mem_singleton] using eq
  · exact False.elim (notPrime bad pr)

private theorem pred : ∀s∈({2}:Finset ℕ), ∀k : ℕ, k%6=2 → k<26 → ¬(k*(s*2366017-1)-1).Prime := by
  intro s hs k mod lt
  obtain rfl := mem_singleton.mp hs
  have check : ∀k∈List.range 26, k%6=2 → composite (k*4732033-1) [5,17,29,67]=true := by decide +kernel
  exact notPrime (check k (List.mem_range.mpr lt) mod)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
theorem impossible {n m : ℕ} (h : Branch n 2366017 m) (bad : ¬Squarefree (seed n)) : False := by
  obtain ⟨p,hp,s,hs,eq⟩:=FermatPeriodDyadic.supplier h bad (by decide)
  have which : s*2366017-1=p := by omega
  have s2 := cover s hs (which ▸ Nat.prime_of_mem_primeFactors hp)
  obtain rfl := mem_singleton.mp s2
  have orig : 4732033∈n.primeFactors := by simpa only [←which] using hp
  have bound := FermatPeriodFrontier.exponent_lower h bad
  have data := branch_window h (by decide) (by omega) {2} (fun _=>26) cover pred
    (by decide) (FermatSixPeriods.far ((h.repeats 2366017).mp (by simp)).1 (by decide))
    (floorNat:=10000199820824) (by decide +kernel) (by decide +kernel)
  let X:=options.toFinset.filter (·∈n.primeFactors)
  change _ ∧ X⊆_ ∧ _ at data
  obtain ⟨_,sub,_,minX,need,clash,_,one⟩:=data
  have head := one 4732033 orig (by decide) (by decide) (by decide) (by decide) (by decide)
  have off : 4732033∉X := fun a=>(by decide : 4732033∉options) (List.mem_toFinset.mp (sub a))
  have cap : (∏p∈insert 4732033 X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368 := by
    rw [prod_insert off,mul_comm]
    exact head
  have high := aboveWeightWindow (insert 4732033 X) cap
  have low := belowWeightWindow X options sub (by decide) (by decide) 10000199820824 minX
  by_cases v63463 : 63463∈X
  · by_cases v131071 : 131071∈X
    · exact high [4732033,63463,131071] (by simp [v63463,v131071]) (by decide) (by decide) (by decide +kernel)
    · by_cases v155383 : 155383∈X
      · exact high [4732033,63463,155383] (by simp [v63463,v155383]) (by decide) (by decide) (by decide +kernel)
      · by_cases v262147 : 262147∈X
        · by_cases v524287 : 524287∈X
          · exact high [4732033,63463,262147,524287] (by simp [v63463,v262147,v524287]) (by decide) (by decide) (by decide +kernel)
          · have v1015423 : 1015423∉X := fun hp=>clash (r:=7933) hp v63463 (by decide) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)
            have v1048573 : 1048573∉X := fun hp=>v524287 (need hp (by decide) (by norm_num1 : Nat.Prime 524287) (by decide))
            have v4194271 : 4194271∉X := fun hp=>v131071 (need hp (by decide) (by norm_num1 : Nat.Prime 131071) (by decide))
            have v8123383 : 8123383∉X := fun hp=>v1015423 (need hp (by decide) (by norm_num1 : Nat.Prime 1015423) (by decide))
            exact low [131071,155383,524287,1015423,1048573,4194271,8123383] (by simp [v131071,v155383,v524287,v1015423,v1048573,v4194271,v8123383]) (by decide +kernel)
        · by_cases v524287 : 524287∈X
          · have v1015423 : 1015423∉X := fun hp=>clash (r:=7933) hp v63463 (by decide) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)
            exact low [131071,155383,262147,1015423] (by simp [v131071,v155383,v262147,v1015423]) (by decide +kernel)
          · exact low [131071,155383,262147,524287] (by simp [v131071,v155383,v262147,v524287]) (by decide +kernel)
  · by_cases v131071 : 131071∈X
    · by_cases v155383 : 155383∈X
      · by_cases v262147 : 262147∈X
        · by_cases v524287 : 524287∈X
          · by_cases v1015423 : 1015423∈X
            · exact high [4732033,131071,155383,262147,524287,1015423] (by simp [v131071,v155383,v262147,v524287,v1015423]) (by decide) (by decide) (by decide +kernel)
            · by_cases v1048573 : 1048573∈X
              · exact high [4732033,131071,155383,262147,524287,1048573] (by simp [v131071,v155383,v262147,v524287,v1048573]) (by decide) (by decide) (by decide +kernel)
              · by_cases v4194271 : 4194271∈X
                · exact high [4732033,131071,155383,262147,524287,4194271] (by simp [v131071,v155383,v262147,v524287,v4194271]) (by decide) (by decide) (by decide +kernel)
                · have v8123383 : 8123383∉X := fun hp=>v1015423 (need hp (by decide) (by norm_num1 : Nat.Prime 1015423) (by decide))
                  have v8662657 : 8662657∉X := fun hp=>clash (r:=19423) hp v155383 (by decide) (by norm_num1) (by decide) (by decide) (by decide) (by decide) (by decide)
                  exact low [63463,1015423,1048573,4194271,8123383,8662657] (by simp [v63463,v1015423,v1048573,v4194271,v8123383,v8662657]) (by decide +kernel)
          · by_cases v1015423 : 1015423∈X
            · have v1048573 : 1048573∉X := fun hp=>v524287 (need hp (by decide) (by norm_num1 : Nat.Prime 524287) (by decide))
              exact low [63463,524287,1048573] (by simp [v63463,v524287,v1048573]) (by decide +kernel)
            · exact low [63463,524287,1015423] (by simp [v63463,v524287,v1015423]) (by decide +kernel)
        · exact low [63463,262147] (by simp [v63463,v262147]) (by decide +kernel)
      · exact low [63463,155383] (by simp [v63463,v155383]) (by decide +kernel)
    · exact low [63463,131071] (by simp [v63463,v131071]) (by decide +kernel)
end FermatPeriod12323

namespace FermatFivePeriods
open FermatK4MultiplierWindow FermatBinaryPartition FermatGlobalPartnerPeriod
open FermatRemainingPeriods (partner divisor)

def pairs : List (ℕ×ℕ) := [(1021,4),(2851,10),(3733,2),(7529,1),(8039,1)]

private theorem cover : ∀v∈FermatSixPeriods.pairs, partner v=2366017 ∨ v∈pairs := by decide +kernel
private theorem subset : ∀v∈pairs, v∈FermatSixPeriods.pairs := by decide +kernel

theorem finite {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n)) :
    ∃k : ℕ, (period y,k)∈pairs ∧ y=partner (period y,k) ∧ divisor (period y,k)∣m := by
  obtain ⟨k,mem,ident,dm⟩:=FermatSixPeriods.finite h bad
  rcases cover _ mem with fixed|good
  · obtain rfl : y=2366017 := ident.trans fixed
    exact False.elim (FermatPeriod12323.impossible h bad)
  · exact ⟨k,good,ident,dm⟩

theorem criterion {n y m : ℕ} (h : Branch n y m) :
    (∃v∈pairs, divisor v∣m) ↔ ¬Squarefree (seed n) := by
  constructor
  · rintro ⟨v,mem,dm⟩
    exact (FermatSixPeriods.criterion h).mp ⟨v,subset v mem,dm⟩
  · intro bad
    obtain ⟨k,mem,_,dm⟩:=finite h bad
    exact ⟨_,mem,dm⟩

end FermatFivePeriods
