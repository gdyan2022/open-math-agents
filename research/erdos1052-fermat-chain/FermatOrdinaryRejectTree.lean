import FermatOrdinaryModTest

/-! A positive lookup identifies an integer whose Fermat tests failed.
Validity of lookup needs only that the stored entries were checked. -/
namespace FermatOrdinaryRejectTree

inductive Tree where
  | empty
  | node (value:ℕ) (left right:Tree)

def Tree.has : Tree → ℕ → Bool
  | .empty,_=>false
  | .node v l r,p=>if p=v then true else if p<v then l.has p else r.has p

def Tree.good : Tree → Bool
  | .empty=>true
  | .node v l r=> !FermatOrdinaryModTest.passes v && l.good && r.good

theorem good_node {v:ℕ} {l r:Tree} (bad:FermatOrdinaryModTest.passes v=false)
    (left:l.good=true) (right:r.good=true) : (Tree.node v l r).good=true := by
  simp [Tree.good,bad,left,right]

theorem failed {t:Tree} (ok:t.good=true) {p:ℕ} (hit:t.has p=true) :
    FermatOrdinaryModTest.passes p=false := by
  induction t with
  | empty=>simp [Tree.has] at hit
  | node v l r ihl ihr=>
    simp only [Tree.good,Bool.and_eq_true_iff,Bool.not_eq_true'] at ok
    by_cases eq:p=v
    · exact eq ▸ ok.1.1
    · by_cases lt:p<v
      · exact ihl ok.1.2 (by simpa [Tree.has,eq,lt] using hit)
      · exact ihr ok.2 (by simpa [Tree.has,eq,lt] using hit)

end FermatOrdinaryRejectTree
#print axioms FermatOrdinaryRejectTree.failed
