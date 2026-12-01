import FermatRankMemoCertificate

/-! Screening by a short product of primes gives a superset of the usual
ordinary candidates. A verified tree stores failures of either original
test and can cover this larger finite list. -/
namespace FermatRankBroadCoverage
open FermatOrdinaryRejectTree
open FermatRankNodeCertificate (Row covered)
open FermatRankBatchCertificate (Key verify)
open FermatNextOrdinaryState (State options admit fixed)
open FermatFixed8039Phase (y)

def wheel : ℕ := 614889782588491410
private theorem divides : wheel ∣ Nat.factorialBinarySplitting 997 := by decide +kernel

def eligible (p:ℕ) : Bool := decide (p%3=1) && decide (p.Coprime wheel)
def broad (xs:List ℕ) (lo hi:ℕ) : List ℕ :=
  FermatNextOrdinaryCandidates.options lo hi y
    (([223,7933,19423]++xs).filter (FermatNextOrdinaryShape.unspent (fixed++xs))) eligible

private theorem included {p lo hi:ℕ} {xs:List ℕ} (hp:p∈options lo hi xs) :
    p∈broad xs lo hi ∧ admit p=true := by
  obtain ⟨raw,t⟩:=List.mem_filter.mp hp
  obtain ⟨low,accepted⟩:=Bool.and_eq_true_iff.mp t
  obtain ⟨z,_⟩:=Bool.and_eq_true_iff.mp accepted
  obtain ⟨res,g⟩:=Bool.and_eq_true_iff.mp z
  have cop:p.Coprime wheel:=(of_decide_eq_true g).of_dvd_right divides
  exact ⟨List.mem_filter.mpr ⟨raw,Bool.and_eq_true_iff.mpr ⟨low,Bool.and_eq_true_iff.mpr ⟨res,decide_eq_true cop⟩⟩⟩,accepted⟩

def fails (p:ℕ) := !(admit p && FermatOrdinaryModTest.passes p)

def audit : Tree → Bool
  | .empty=>true
  | .node v l r=>fails v && audit l && audit r

theorem audit_node {v:ℕ} {l r:Tree} (vbad:fails v=true) (hl:audit l=true) (hr:audit r=true) :
    audit (.node v l r)=true := by simp [audit,vbad,hl,hr]

theorem miss {t:Tree} (ok:audit t=true) {p:ℕ} (hit:t.has p=true) : fails p=true := by
  induction t with
  | empty=>simp [Tree.has] at hit
  | node v l r ihl ihr=>
    simp only [audit,Bool.and_eq_true_iff] at ok
    by_cases eq:p=v
    · exact eq ▸ ok.1.1
    · by_cases lt:p<v
      · exact ihl ok.1.2 (by simpa [Tree.has,eq,lt] using hit)
      · exact ihr ok.2 (by simpa [Tree.has,eq,lt] using hit)

def check (t:Tree) (xs:List ℕ) (lo hi:ℕ) (cs:List ℕ) : Bool :=
  (broad xs lo hi).all fun p=>cs.contains p || t.has p

theorem covered_of_check {t:Tree} (ok:audit t=true) {xs cs:List ℕ} {lo hi:ℕ}
    (pass:check t xs lo hi cs=true) : covered xs lo hi cs=true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨inBig,accepted⟩:=included hp
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp pass p inBig) with known | hit
  · exact Bool.or_eq_true_iff.mpr (Or.inl known)
  · have neg:=miss ok hit
    exact Bool.or_eq_true_iff.mpr (Or.inr (by simpa [fails,accepted] using neg))

theorem verified {t:Tree} (ok:audit t=true) {j a:ℕ} {done_:List Key} {rs:List Row}
    (pass:FermatRankMemoCertificate.batchUsing (check t) j a done_ rs=true) :
    verify j a done_ rs=true := FermatRankMemoCertificate.using_valid (fun h=>covered_of_check ok h) pass

end FermatRankBroadCoverage
#print axioms FermatRankBroadCoverage.covered_of_check
#print axioms FermatRankBroadCoverage.verified
