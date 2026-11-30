import FermatNextOrdinaryShape

/-! Finite arithmetic certificate for a least omitted ordinary prime.
The search never forms powers above the upper endpoint except for one
multiplication by a fixed base in the stopping test. -/
namespace FermatNextOrdinaryCandidates
open FermatOrdinaryPool (products)

def multiples (ratio cap : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, a => if a ≤ cap then a :: multiples ratio cap n (a*ratio) else []

theorem hit {r cap exp fuel a : ℕ} (pos : 0<r) (before : exp<fuel)
    (small : a*r^exp≤cap) : a*r^exp∈multiples r cap fuel a := by
  induction exp generalizing a fuel with
  | zero =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    simp [multiples,show a≤cap by simpa using small]
  | succ e ih =>
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
    have eq : a*r^(e+1)=(a*r)*r^e := by rw [pow_succ']; ac_rfl
    have bound : a≤cap := (Nat.le_mul_of_pos_right _ (pow_pos pos _)).trans small
    rw [multiples,if_pos bound,eq]
    exact List.mem_cons_of_mem _ (ih (by omega) (eq ▸ small))

def options (lo hi y : ℕ) (slots : List ℕ) (admit : ℕ → Bool) : List ℕ :=
  let cap := hi+1
  let height := cap.size+1
  let divisors := products (cap/2) slots
  let shifts := divisors.flatMap fun d =>
    (multiples 65537 cap height (2*d)).flatMap fun s =>
      (multiples y cap height s).flatMap fun t => multiples 2 cap height t
  (shifts.map (·-1)).filter fun p => decide (lo≤p) && admit p

theorem contains {lo hi y q i j k d : ℕ} {slots : List ℕ} {admit : ℕ → Bool}
    (ip : 0 < i) (yl : 2 ≤ y) (range : lo ≤ q ∧ q ≤ hi) (keep : admit q=true)
    (form : q+1=2^i*65537^j*y^k*d)
    (member : d∈products ((hi+1)/2) slots) :
    q∈options lo hi y slots admit := by
  let cap := hi+1
  let s := (2*d)*65537^j
  let t := s*y^k
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  have eq : t*2^l=q+1 := by
    rw [form,pow_succ]
    dsimp only [t,s]
    ac_rfl
  have bound : t*2^l≤cap := eq ▸ Nat.succ_le_succ range.2
  have tb : t≤cap := (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)).trans bound
  have sb : s≤cap := (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0<y) _)).trans tb
  have dp : 0 < d := by
    by_contra! neg
    have zero : d=0 := by omega
    simp [zero,t,s] at eq
  have ss : 0 < s := Nat.mul_pos (by omega) (pow_pos (by decide) _)
  have tp : 0 < t := Nat.mul_pos ss (pow_pos (by omega) _)
  have limit {a r e : ℕ} (aa : 0<a) (rr : 2≤r) (mm : a*r^e≤cap) : e<cap.size+1 := by
    have size : 2^e≤cap := (Nat.pow_le_pow_left rr e).trans
      ((Nat.le_mul_of_pos_left _ aa).trans mm)
    have small : 2^e < 2^cap.size := size.trans_lt (Nat.lt_size_self cap)
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp small
    omega
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨q+1,?_,by omega⟩,Bool.and_eq_true_iff.mpr ⟨decide_eq_true range.1,keep⟩⟩
  apply List.mem_flatMap.mpr
  refine ⟨d,member,List.mem_flatMap.mpr ⟨s,?_,List.mem_flatMap.mpr ⟨t,?_,?_⟩⟩⟩
  · exact hit (by decide) (limit (by omega) (by decide) sb) sb
  · exact hit (by omega) (limit ss yl tb) tb
  · rw [←eq]
    exact hit (by decide) (limit tp (by decide) bound) bound

end FermatNextOrdinaryCandidates
#print axioms FermatNextOrdinaryCandidates.contains
