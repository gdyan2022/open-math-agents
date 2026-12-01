import FermatRankMemoCertificate

/-! After fixing the product of the ordinary factors in a shift, all its
other factors have bases 2, 65537, and 1543489. A certified finite family
can therefore serve many different ordinary-prime prefixes. -/
namespace FermatRankFamilyTable
open FermatNextOrdinaryCandidates (multiples)
open FermatNextOrdinaryState (options admit fixed)
open FermatFixed8039Phase (y)
open FermatRankNodeCertificate (Row covered)
open FermatRankBatchCertificate (Key verify)

def slots (xs:List ℕ) : List ℕ :=
  ([223,7933,19423]++xs).filter (FermatNextOrdinaryShape.unspent (fixed++xs))

def shifts (d hi:ℕ) : List ℕ :=
  let cap:=hi+1
  let height:=cap.size+1
  (multiples 65537 cap height (2*d)).flatMap fun s=>
    (multiples y cap height s).flatMap fun t=>multiples 2 cap height t

private theorem within {r a b fuel d p:ℕ} (ab:a ≤ b) :
    ∀{more:ℕ},fuel ≤ more → p∈multiples r a fuel d → p∈multiples r b more d := by
  induction fuel generalizing d with
  | zero=>simp [multiples]
  | succ n ih=>
    intro more bound mem
    obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : more≠0)
    by_cases da:d ≤ a
    · rw [multiples,if_pos da] at mem
      rw [multiples,if_pos (da.trans ab)]
      rcases List.mem_cons.mp mem with e|old
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons_of_mem _ (ih (by omega) old)
    · simp [multiples,da] at mem

private theorem bounded {r a fuel d p:ℕ} (mem:p∈multiples r a fuel d):p ≤ a:=by
  induction fuel generalizing d with
  | zero=>simp [multiples] at mem
  | succ n ih=>
    by_cases h:d ≤ a
    · rw [multiples,if_pos h] at mem
      rcases List.mem_cons.mp mem with eq|tail
      · exact eq ▸ h
      · exact ih tail
    · simp [multiples,h] at mem

private theorem larger {d hi top s:ℕ} (bound:hi ≤ top) (mem:s∈shifts d hi) : s∈shifts d top := by
  have cap:hi+1 ≤ top+1:=by omega
  have fuel:(hi+1).size+1 ≤ (top+1).size+1:=by have :=Nat.size_le_size cap; omega
  obtain ⟨u,um,tail⟩:=List.mem_flatMap.mp mem
  obtain ⟨v,vm,final⟩:=List.mem_flatMap.mp tail
  exact List.mem_flatMap.mpr ⟨u,within cap fuel um,List.mem_flatMap.mpr ⟨v,within cap fuel vm,within cap fuel final⟩⟩

structure Family where
  d : ℕ
  low : ℕ
  high : ℕ
  candidates : List ℕ

def Family.checked (e:Family) : Bool :=
  (shifts e.d e.high).all fun s=>
    let p:=s-1
    decide (p<e.low) || e.candidates.contains p || !admit p || !FermatOrdinaryModTest.passes p

inductive Table where
  | empty
  | node (e:Family) (left right:Table)

def Table.find : Table → ℕ → Option Family
  | .empty,_=>none
  | .node e l r,d=>if d=e.d then some e else if d<e.d then l.find d else r.find d

def Table.valid : Table → Bool
  | .empty=>true
  | .node e l r=>e.checked && l.valid && r.valid

theorem node_ok {e:Family} {l r:Table} (a:e.checked=true) (b:l.valid=true) (c:r.valid=true) :
    (Table.node e l r).valid=true := by simp [Table.valid,a,b,c]

private theorem found {t:Table} {d:ℕ} {e:Family} (ok:t.valid=true) (hit:t.find d=some e) :
    e.d=d ∧ e.checked=true := by
  induction t with
  | empty=>simp [Table.find] at hit
  | node s l r ihl ihr=>
    obtain ⟨head,c⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp head
    by_cases eq:d=s.d
    · have same:s=e:=by simpa [Table.find,eq] using hit
      subst e
      exact ⟨eq.symm,a⟩
    · by_cases lt:d<s.d
      · exact ihl b (by simpa [Table.find,eq,lt] using hit)
      · exact ihr c (by simpa [Table.find,eq,lt] using hit)

def part (t:Table) (lo hi:ℕ) (cs:List ℕ) (d:ℕ) : Bool :=
  match t.find d with
  | none=>false
  | some e=>decide (e.low ≤ lo ∧ hi ≤ e.high) &&
      e.candidates.all (fun p=>decide (p<lo ∨ hi<p) || cs.contains p)

def cover (t:Table) (xs:List ℕ) (lo hi:ℕ) (cs:List ℕ) : Bool :=
  decide (hi<lo) || (FermatOrdinaryPool.products ((hi+1)/2) (slots xs)).all (part t lo hi cs)

theorem covered_of_table {t:Table} (ok:t.valid=true) {xs cs:List ℕ} {lo hi:ℕ}
    (pass:cover t xs lo hi cs=true) : covered xs lo hi cs=true := by
  apply List.all_eq_true.mpr
  intro p pm
  obtain ⟨raw,keep⟩:=List.mem_filter.mp pm
  obtain ⟨low,accepted⟩:=Bool.and_eq_true_iff.mp keep
  have lower:=of_decide_eq_true low
  obtain ⟨s,sm,eq⟩:=List.mem_map.mp raw
  obtain ⟨d,dm,sd⟩:=List.mem_flatMap.mp sm
  change s∈shifts d hi at sd
  have upper:p ≤ hi:=by
    obtain ⟨u,_,um⟩:=List.mem_flatMap.mp sd
    obtain ⟨v,_,vm⟩:=List.mem_flatMap.mp um
    have sb:s ≤ hi+1:=bounded vm
    omega
  rcases Bool.or_eq_true_iff.mp pass with empty|all
  · have :=of_decide_eq_true empty
    omega
  have valid:=List.all_eq_true.mp all d dm
  unfold part at valid
  split at valid
  · contradiction
  next e hit=>
    obtain ⟨range,candidates⟩:=Bool.and_eq_true_iff.mp valid
    obtain ⟨ll,hh⟩:=of_decide_eq_true range
    obtain ⟨ed,table⟩:=found ok hit
    have mem:s∈shifts e.d e.high:=ed ▸ larger hh sd
    have answer:=List.all_eq_true.mp table s mem
    change (((decide (s-1<e.low) || e.candidates.contains (s-1)) || !admit (s-1)) || !FermatOrdinaryModTest.passes (s-1))=true at answer
    rw [eq] at answer
    have notBelow:¬p<e.low:=by omega
    simp only [notBelow,decide_false,Bool.false_or,accepted,Bool.not_true,Bool.or_false] at answer
    rcases Bool.or_eq_true_iff.mp answer with yes|failed
    · have hcs:=List.all_eq_true.mp candidates p (List.contains_iff_mem.mp yes)
      have inRange:¬(p<lo ∨ hi<p):=by omega
      simp only [inRange,decide_false,Bool.false_or] at hcs
      exact Bool.or_eq_true_iff.mpr (Or.inl hcs)
    · exact Bool.or_eq_true_iff.mpr (Or.inr failed)

theorem verified {t:Table} (ok:t.valid=true) {j a:ℕ} {done_:List Key} {rs:List Row}
    (pass:FermatRankMemoCertificate.batchUsing (cover t) j a done_ rs=true) :
    verify j a done_ rs=true := FermatRankMemoCertificate.using_valid (fun h=>covered_of_table ok h) pass

end FermatRankFamilyTable
#print axioms FermatRankFamilyTable.verified
