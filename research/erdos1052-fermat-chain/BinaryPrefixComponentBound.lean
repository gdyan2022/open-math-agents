import BinaryLastPeriod
import BinaryFixed8039Required

/-! Component bounds from any specified prefix of ordinary primes. All
concrete tests use reduced rational denominators for the prefix product. -/
namespace FermatPrefixComponent
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatAdaptiveSeparation (unit ratio)
open FermatResidualActual (weight)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052 (unitComponentBalance)

theorem prepare {n y m J N d R : ℕ} (h : Branch n y m) (F : Finset ℕ)
    (sub : F⊆ordinary n {65537,y}) (few : (ordinary n {65537,y}).card≤J)
    (count : J+3≤R+F.card) (num : (∏p∈F,unit p)=ratio N d) :
    let U:=n.primeFactors\F
    2∈U ∧ U.card≤R ∧ (∀p∈U,0<weight n p) ∧ ratio N d*(∏p∈U,unit (weight n p))=2 := by
  let P:=ordinary n {65537,y}
  let U:=n.primeFactors\F
  have all : F⊆n.primeFactors := fun _ mp=>mem_of_mem_erase (mem_filter.mp (sub mp)).1
  have two : 2∈U:=mem_sdiff.mpr ⟨binary h,fun m=>(prime (sub m)).2 rfl⟩
  have up : n.primeFactors⊆insert 2 (insert 65537 (insert y P)):=by
    intro p hp
    by_cases b:p=2
    · simp [b]
    by_cases z:p=65537
    · simp [z]
    by_cases a:p=y
    · simp [a]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨b,hp⟩,by simp [z,a]⟩)))
  have ncap:=card_le_card up
  have b1:=card_insert_le 2 (insert 65537 (insert y P))
  have b2:=card_insert_le 65537 (insert y P)
  have b3:=card_insert_le y P
  have sz:=card_sdiff_add_card_eq_card all
  change P.card≤J at few
  have tot : U.card≤R := by dsimp only [U]; omega
  have known (p : ℕ) (mp : p∈F) : weight n p=p := by
    have b: p≠2 := (prime (sub mp)).2
    have out : p∉({65537,y}:Finset ℕ) := (mem_filter.mp (sub mp)).2
    have eq:=simple h (all mp) b (fun e=>out (by simp [e])) (fun e=>out (by simp [e]))
    simp only [weight,eq,pow_one]
  have pr : (∏p∈F,unit (weight n p))=ratio N d :=
    (prod_congr rfl (fun p hp=>congrArg unit (known p hp))).trans num
  have balance : (∏p∈n.primeFactors,unit (weight n p))=2:=by
    simpa only [unit,weight,Nat.cast_pow] using unitComponentBalance h.perfect
  have mult:=prod_sdiff (f:=fun p=>unit (weight n p)) all
  rw [pr,balance,mul_comm] at mult
  have pos (p : ℕ) (mp : p∈U) : 0<weight n p:=pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp mp).1).pos _
  exact ⟨two,tot,pos,mult⟩

theorem estimate {n y m J N d bound R : ℕ} (h : Branch n y m) (F : Finset ℕ)
    (sub : F⊆ordinary n {65537,y}) (few : (ordinary n {65537,y}).card≤J)
    (count : J+3≤R+F.card) (dp : 0<d) (num : (∏p∈F,unit p)=ratio N d)
    (cap : 2*R*d≤2^bound) : n.factorization 2≤bound*2^(R-1) := by
  obtain ⟨two,tot,pos,mult⟩:=prepare h F sub few count num
  have b:=UnitaryResidualComponents.component_bound dp (le_refl d) tot pos mult 2 two
  have max := b.trans (Nat.pow_le_pow_left cap (2^(R-1)))
  change 2^n.factorization 2≤(2^bound)^(2^(R-1)) at max
  rw [←pow_mul] at max
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp max

end FermatPrefixComponent
#print axioms FermatPrefixComponent.prepare
#print axioms FermatPrefixComponent.estimate
