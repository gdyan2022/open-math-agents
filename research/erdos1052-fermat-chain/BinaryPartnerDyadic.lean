import BinaryRemainingPeriods
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Large partners in the branch must have a prime of the form
2^i*y-1 with 0 ≤ i ≤ 11. The table exhibits proper factors at every
position for the rejected partners. -/
namespace FermatPeriodDyadic
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.Partner (forcedDyadicPrime)

def scales : List ℕ := [1,2,4,8,16,32,64,128,256,512,1024,2048]

theorem supplier {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n))
    (large : 350000 ≤ y) : ∃p∈n.primeFactors, ∃s∈scales, p+1=s*y := by
  have ne : y≠65537 := by omega
  have a := FermatRemainingPeriods.exponent_lower h bad
  apply forcedDyadicPrime h.perfect h.repeats (by simp) ?_ ?_ ?_ (Finset.card_pair ne.symm) (by simp) ne large
  · intro p hp
    apply h.known p
    simpa only [FermatBand7933.core,Finset.mem_insert,Finset.mem_singleton,List.mem_cons,
      List.not_mem_nil,or_false] using hp
  · rw [←Nat.factorization_def _ Nat.prime_two]
    omega
  · intro p prime dvd simple low
    by_cases two : p=2
    · exact Or.inl two
    · apply Or.inr
      have present := h.gap p prime two dvd simple low
      simpa only [FermatBand7933.core,Finset.mem_insert,Finset.mem_singleton] using present

def rows : List (ℕ×List ℕ) := [
  (364993,[2,3,5,13,79,4759]),
  (2563009,[2,3,7,13,103,109,503]),
  (11227201,[2,3,11,13,23,67,349,2351]),
  (505537,[2,3,5,7,11,37]),
  (2082049,[2,3,7,11,17,461,7927]),
  (15841729,[2,3,7,13,31,257,34171]),
  (2319553,[2,3,5,13,23,29]),
  (1619329,[2,3,11,53,683,1249,10139,23417]),
  (6882817,[2,3,5,7,9437,15497]),
  (887233,[2,3,5,7,11,73]),
  (892609,[2,3,7,41,311,947,1489]),
  (3745537,[2,3,5,19,10909,15427]),
  (10583233,[2,3,5,17,113,137]),
  (11973889,[2,3,7,13,29,47,463]),
  (1040449,[2,3,7,17,191,3457]),
  (7561921,[2,3,17,23,101,2857,5651]),
  (5032513,[2,3,5,13,43,4051]),
  (1693249,[2,3,11,17,23,29,53]),
  (1858369,[2,3,7,11,13,79,353]),
  (11889793,[2,3,5,13,73,83]),
  (2058817,[2,3,5,11,13,23]),
  (2069953,[2,3,5,7,11,197]),
  (2354497,[2,3,5,11,31,523]),
  (2465473,[2,3,5,19,251,479]),
  (2836033,[2,3,5,7,13,37]),
  (5713537,[2,3,5,7,13,89]),
  (3281857,[2,3,5,13,619,4793]),
  (3433153,[2,3,5,29,103,179]),
  (13970689,[2,3,11,29,41,79,167,7817]),
  (13999873,[2,3,5,11,23,61]),
  (8992129,[2,3,19,23,37,41,3557,6691]),
  (14636737,[2,3,5,13,17]),
  (5080129,[2,3,11,13,17,23,31,1319]),
  (15547969,[2,3,11,13,19,37,1051,6863]),
  (10465153,[2,3,5,11,101,131]),
  (6075457,[2,3,5,13,29,9719]),
  (6246337,[2,3,5,83,109,967]),
  (12610177,[2,3,5,13,19,37]),
  (6641473,[2,3,5,17,23]),
  (13777537,[2,3,5,7,911,6869]),
  (7142209,[2,3,7,19,41,587,601]),
  (16516993,[2,3,5,23,41,47]),
  (8590273,[2,3,5,19,37,79]),
  (8822977,[2,3,5,7,13,9859]),
  (10301377,[2,3,5,7,13,1051]),
  (10437313,[2,3,5,11,31,89]),
  (10650049,[2,3,7,17,37,151,18539]),
  (11147713,[2,3,5,13,19,47]),
  (11789377,[2,3,5,11,97,719]),
  (11790529,[2,3,7,17,23,41]),
  (12291649,[2,3,11,13,23,67,83,1567]),
  (13077313,[2,3,5,7,11,13]),
  (13224769,[2,3,11,29,53,59,73,827]),
  (13854913,[2,3,5,7,17,47]),
  (14975809,[2,3,7,11,23,167,15473]),
  (15590977,[2,3,5,11,29,263]),
  (15698113,[2,3,5,7,13,223]),
  (16262593,[2,3,5,7,11,53]),
  (16746817,[2,3,5,11,41,587])]

def test (x : ℕ×List ℕ) : Bool :=
  decide (350000 ≤ x.1) && scales.all fun s=>x.2.any fun d=>
    decide (1 < d ∧ d < s*x.1-1 ∧ d∣s*x.1-1)

private theorem checked : ∀x∈rows, test x=true := by decide +kernel

theorem impossible {n y m : ℕ} (h : Branch n y m) (bad : ¬Squarefree (seed n))
    {x : ℕ×List ℕ} (mem : x∈rows) (same : y=x.1) : False := by
  obtain ⟨low,ok⟩:=Bool.and_eq_true_iff.mp (checked x mem)
  obtain ⟨p,hp,s,hs,eq⟩:=supplier h bad (same ▸ of_decide_eq_true low)
  obtain ⟨d,_,comp⟩:=List.any_eq_true.mp (List.all_eq_true.mp ok s hs)
  obtain ⟨dl,dh,div⟩:=of_decide_eq_true comp
  have val : s*x.1-1=p := by rw [←same,←eq]; omega
  rw [val] at dh div
  rcases (Nat.dvd_prime (Nat.prime_of_mem_primeFactors hp)).mp div with one|whole <;> omega

end FermatPeriodDyadic
