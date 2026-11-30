import FermatFixedPoolExtension

/-! The second support window for period 1021. At most one additional
ordinary prime can occur between 10^14 and 10^15 across all four compatible
first-window states. The candidate test needs only explicit proper divisors. -/
namespace FermatFixed1021Second
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatFixedPoolActual

def common : Finset ℕ :=
  {131071,155383,262147,1015423,1568257,3136513,4194271,8123383,33554167,
    401473663,7482723967,2524471241377,4398113619967,4918866309127}
def maximum : Finset ℕ := insert 70369817919487 (insert 80783079724063 common)
def slots : Finset ℕ := {33554167,401473663,7482723967,2524471241377,
  4398113619967,4918866309127,70369817919487,80783079724063}
def extra : Finset ℕ := {420976051355647}
def large : Finset ℕ := maximum∪extra
def lo : ℕ := 100000000000000
def hi : ℕ := 1000000000000000
def partner : ℕ := 784129

private def factors : List ℕ := [5,7,13,17,19,37,41,43,127,467,2351,4933,31489,
  2167447,3254521,9014141,9196871]
private def candidate (v:ℕ) : Bool :=
  let p:=v-1
  decide (p ≤ lo ∨ hi < p ∨ p%3≠1 ∨ p∈extra) ||
    factors.any (fun r=>decide (1 < r ∧ r < p ∧ r∣p))
private def row (d:ℕ) : Bool :=
  (List.range 50).all (fun i=> i==0 || (List.range 4).all (fun a=>
    (List.range 3).all (fun b=>candidate (2^i*65537^a*partner^b*d))))

private theorem finite_rows : ∀d∈insert 1 (slots∪extra),row d=true := by decide +kernel

theorem candidates {p:ℕ} (bp:lo < p) (pw:p ≤ hi) (pr:p.Prime) (res:p%3=1)
    (i a b d:ℕ) (ip:0 < i) (dm:d∈insert 1 (slots∪extra))
    (shape:p+1=2^i*65537^a*partner^b*d) : p∈extra := by
  have bound {r t u:ℕ} (pos:0 < r) (dv:r^t∣p+1) (size:hi+1 < r^u):t < u:=by
    by_contra! bad
    have le: r^u ≤ p+1 := (Nat.pow_le_pow_right pos bad).trans (Nat.le_of_dvd (Nat.succ_pos p) dv)
    omega
  have di:2^i∣p+1:=by rw [shape]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have dz:65537^a∣p+1:=by rw [shape]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have dy:partner^b∣p+1:=by rw [shape]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have r:=List.all_eq_true.mp (finite_rows d dm) i (List.mem_range.mpr
    (bound (by decide) di (by decide : hi+1 < 2^50)))
  have q:=(Bool.or_eq_true_iff.mp r).resolve_left (by simpa using (Nat.ne_of_gt ip))
  have s:=List.all_eq_true.mp q a (List.mem_range.mpr (bound (by decide) dz (by decide : hi+1 < 65537^4)))
  have t:=List.all_eq_true.mp s b (List.mem_range.mpr (bound (by decide) dy (by decide : hi+1 < partner^3)))
  rw [←shape] at t
  change (decide (p ≤ lo ∨ hi < p ∨ p%3≠1 ∨ p∈extra) ||
    factors.any (fun r=>decide (1 < r ∧ r < p ∧ r∣p)))=true at t
  rcases Bool.or_eq_true_iff.mp t with ok|bad
  · rcases of_decide_eq_true ok with l|u|m|e
    · omega
    · omega
    · exact (m res).elim
    · exact e
  · obtain ⟨q,_,h⟩:=List.any_eq_true.mp bad
    obtain ⟨ql,qh,qd⟩:=of_decide_eq_true h
    rcases (Nat.dvd_prime pr).mp qd with one|all <;> omega

private theorem enabled {X:Finset ℕ} (small:common⊆X) (big:X⊆maximum):available X⊆slots:=by
  let A:Finset ℕ:=({223,7933,19423}∪maximum).filter (fun r=>∀p∈common,¬r∣p+1)
  have yes:A⊆slots:=by decide +kernel
  intro r hr
  obtain ⟨mem,free⟩:=mem_filter.mp hr
  apply yes
  exact mem_filter.mpr ⟨(mem_union.mp mem).elim (mem_union_left _) (fun z=>mem_union_right _ (big z)),
    fun p pm=>free p (small pm)⟩

theorem covered {n m:ℕ} (h:Branch n partner m) (L:Finset ℕ)
    (legal:selected n L⊆outside n partner)
    (first:∀p∈outside n partner,p ≤ lo → p∈L)
    (small:common⊆selected n L) (big:selected n L⊆maximum) :
    ∀p∈outside n partner,p ≤ hi → p∈large := by
  have all:=FermatFixedPoolExtension.complete (W:=hi) (H:=33554167) h
    (by decide : partner≠65537) L slots extra legal first (enabled small big)
    (by decide +kernel) (by decide) (fun _ b w pr r=>candidates b w pr r)
  intro p pm pw
  rcases mem_union.mp (all p pm pw) with pl|pe
  · exact mem_union_left _ (big (mem_filter.mpr ⟨pl,
      mem_of_mem_erase (mem_filter.mp (mem_sdiff.mp pm).1).1⟩))
  · exact mem_union_right _ pe

end FermatFixed1021Second
#print axioms FermatFixed1021Second.candidates
#print axioms FermatFixed1021Second.covered
