import FermatWeightedDyadicWindow
import BinaryMultiplierPrimes

/-! For the actual low branch, the canonical gap of @jaredsaintaubin
(#44980 and its preceding 43-prime window) imposes a lower bound on the
weighted dyadic source budget. The finite set may include any extra scales. -/
namespace FermatWeightedDyadic
open FermatK4MultiplierWindow
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052

def budget (y:ℕ) (S:Finset ℕ) : ℚ :=
  2*53/64000000001+12/64000000001+
    2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573)+coefficient S*(1/(y:ℚ))

def floorValue (y:ℕ) : ℚ := (10000201301987:ℚ)/10000000000000 *
  ((1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2))

set_option maxHeartbeats 1000000 in
theorem necessary {n y m:ℕ} (h:Branch n y m) (yz:y≠65537) (a48:48≤n.factorization 2)
    (S:Finset ℕ) (keep:∀s∈scales,(s*y-1).Prime → s∈S) :
    (34360432957/34359738368:ℚ)*(1-budget y S) < floorValue y := by
  have yl:=h.lower
  have yh:=h.upper
  have ycap:y<1000000000:=by omega
  have known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n := by
    intro p hp
    apply h.known
    simpa only [FermatBand7933.core,Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hp
  have narrow (p:ℕ) (pp:p.Prime) (nt:p≠2) (dv:p∣n) (sq:¬p^2∣n) (low:p<49468) :
      p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ) := by
    simpa only [FermatBand7933.core,Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false]
      using h.gap p pp nt dv sq low
  have excluded:=noListedPartner h.perfect h.repeats (by simp) known
    (by simpa only [Nat.factorization_def _ Nat.prime_two] using a48)
    (by
      intro p pp dv sq low
      by_cases nt:p=2
      · exact Or.inl nt
      · exact Or.inr (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using narrow p pp nt dv sq low))
    (Finset.card_pair yz.symm) (by simp) yz
  let opts : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
  have notOpt : y∉opts := fun h => excluded ((show ∀p∈opts,p<1000000000 → p∈([63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863]:List ℕ) by decide) y h ycap)
  have opt (r : ℕ) (hr : r∈opts) : 19423<r ∧ r≤64000000000 ∧ r≠65537 ∧ r≠y := by
    obtain ⟨l,b,z⟩ := (show ∀p∈opts,19423<p ∧ p≤64000000000 ∧ p≠65537 by decide) r hr
    exact ⟨l,b,z,fun eq=>notOpt (eq ▸ hr)⟩
  have simple (r:ℕ) (pr:r.Prime) (r2:r≠2) (rz:r≠65537) (ry:r≠y) : ¬r^2∣n:=by
    intro sq
    have mem:=(h.repeats r).mpr ⟨pr,r2,sq⟩
    simp only [Finset.mem_insert,Finset.mem_singleton,rz,ry,or_self] at mem
  have nn:=h.perfect.2.ne'
  have za:=(h.repeats 65537).mp (by simp)
  have ya:=(h.repeats y).mp (by simp)
  have ez:=(za.1.pow_dvd_iff_le_factorization nn).mp za.2.2
  have ey:=(ya.1.pow_dvd_iff_le_factorization nn).mp ya.2.2
  by_contra! floorCheck
  have pos:0<floorValue y:=by unfold floorValue; positivity
  have small:budget y S<1:=by nlinarith only [pos,floorCheck]
  have bnd : 2*((10+opts.length:ℕ):ℚ)/((64000000000:ℚ)+1)+12/((64000000000:ℚ)+1)+
      2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573)+coefficient S*(1/(y:ℚ))≤budget y S := by
    rw [show opts.length=43 by decide]
    norm_num [budget]
  obtain ⟨X,sub,hi,lo,need,clash⟩ := weightedWindow opts h.perfect a48 ez ya.1 ey (by omega) yz simple known opt
    (by decide) narrow pairWindow64000000000 keep (b:=budget y S) bnd small floorCheck
  apply canonicalGap X sub hi lo need
  intro p q r hp hq ne pr r2 rz mem dp dq
  have ry : r≠y := by
    intro eq
    subst r
    rcases List.mem_append.mp mem with hs|ho
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs; omega
    · exact notOpt ho
  exact clash hp hq ne pr r2 rz ry dp dq

end FermatWeightedDyadic
#print axioms FermatWeightedDyadic.necessary
