import ShortPartnerOrder
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Apply the 65537 supplier chain at index four directly to the
original sparse branch. The companion prime lies between 40423 and
17000000 and both repeated exponents are divisible by four. The source
chains and seven dyadic exclusions use K4BinaryLayers.lean. The
partner estimates use the merged #39881 and #44980. -/

/- The index-four description includes the partner bounds of #39881 and
#44980 and the ordinary source chain in the 65537 component. -/
namespace FermatIndexProof
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.Partner (partnerByResidue)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.SquareComponent (thirdRepeaterFromSquare)

set_option maxHeartbeats 900000 in
theorem index_four :
  ∀n y m:ℕ,let a:=padicValNat 2 n
    let S:Finset ℕ:={65537,y}
    let P:=(n.primeFactors.erase 2).filter (fun p=>p∉S)
    Erdos1052.IsUnitaryPerfect n → (∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → y≠65537 → 25000≤y →
    48≤a → Odd m → a=16*m → 8∣n.factorization 65537 → (∏p∈S,(1+5/(p:ℚ)))≤5001/5000 →
    (∀p∈({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ),p∣n) →
    (∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ)) → 40423≤y ∧ y<17000000 ∧ (y%3=2 → y<8500000) ∧ 4∣n.factorization y ∧
    ¬65537∣m ∧ (2^a+1).factorization 65537=1 ∧ (∀s∈({67,74,97,193,205,212,289}:Finset ℕ),n.factorization 65537%(2*2^s)≠2^s) ∧ (∃p∈P,Odd ((p+1).factorization 65537) ∧ (p=262147 ∨ 1073758207≤p)) ∧ ((∃p∈P,1073758207≤p ∧ ∃q∈({65537,262147,116917561}:Finset ℕ),q∣p+1) ∨
      (262147∈P ∧ 116917561∈P ∧ 116917561∣1+y^n.factorization y ∧ n.factorization y%8=4 ∧ 3733∣n.factorization y)) := by
  intro n y m
  dsimp only
  intro hn spec ne yl ha om em ez thin known gap
  let S:Finset ℕ:={65537,y}
  let C:List ℕ:=[3,5,7,19,31,223,607,3967,7933,19423]
  have memZ : 65537∈S := by simp [S]
  have memY : y∈S := by simp [S]
  have card : S.card=2 := by simp [S,ne.symm]
  have bases (p:ℕ) (mem:p∈C) : p∣n := by
    apply known
    simpa only [C,List.mem_cons,List.not_mem_nil,or_false,mem_insert,mem_singleton] using mem
  have front (p:ℕ) (pr:p.Prime) (p2:p≠2) (dn:p∣n) (ns:¬p^2∣n) (lo:p<49468) : p∈C := by
    simpa only [C,List.mem_cons,List.not_mem_nil,or_false,mem_insert,mem_singleton] using gap p pr p2 dn ns lo
  have gap' (p:ℕ) (pr:p.Prime) (dn:p∣n) (ns:¬p^2∣n) (lo:p<49468) :
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967 ∨ p=7933 ∨ p=19423 := by
    by_cases h:p=2
    · exact Or.inl h
    · exact Or.inr (by simpa only [C,List.mem_cons,List.not_mem_nil,or_false] using front p pr h dn ns lo)
  have yd := (spec y).mp memY
  have floor := otherPrimeFloor memZ memY ne yd.1.pos thin
  have yodd := yd.1.odd_of_ne_two yd.2.1
  have yfloor : 40422<y := by have yo := Nat.odd_iff.mp yodd; clear * - yo floor; omega
  obtain ⟨cap,cap2⟩ := partnerByResidue hn spec memZ bases ha gap' card memY ne
  have excluded := noListedPartner hn spec memZ bases ha gap' card memY ne
  have ey : Even (n.factorization y) := by
    by_contra bad
    exact excluded (oddPartner hn spec memZ bases ha gap' thin card memY ne (Nat.not_even_iff_odd.mp bad))
  have notTwo : n.factorization y%4≠2 := by
    intro phase
    obtain ⟨r,mem,away,other,_⟩ := thirdRepeaterFromSquare hn spec memY bases front yfloor cap phase
    simp only [mem_insert,mem_singleton] at mem
    exact mem.elim away other
  have four : 4∣n.factorization y := by have ev := Nat.even_iff.mp ey; clear * - ev notTwo; omega
  have ep := Nat.factorization_def n Nat.prime_two
  obtain ⟨idx,val,sup,chain⟩ := FermatK4BinaryChain.actual hn spec rfl yl cap2 known gap (ep.trans em) om ez four
  have phases := FermatK4LayerPhases.excluded hn spec yl (known 3 (by decide)) (known 5 (by decide)) (known 19 (by decide))
  refine ⟨yfloor,cap,cap2,four,idx,ep ▸ val,phases,sup,?_⟩
  rcases chain with high|⟨u,v,hit,form⟩
  · exact Or.inl high
  · obtain ⟨j,ej⟩ := four
    have jo : Odd j := by
      apply Nat.odd_iff.mpr
      clear * - form ej
      omega
    have dj := FermatK4PartnerActual.forced hn spec yl cap cap2 known gap jo ej hit
    exact Or.inr ⟨u,v,hit,form,by rw [ej]; exact dj.mul_left 4⟩
end FermatIndexProof
