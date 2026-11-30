import BinaryFixedBoxRules

/-! Recover all subset products in one prescribed residue class using a
finite certificate for each half. The separating bit table is checked on
both halves, including any entries that occur in both residue lists. -/
namespace FermatSubsetProductSieve
open Finset

def products : List ℕ → List ℕ
  | [] => [1]
  | a::as => let l:=products as; l++l.map (a*·)

theorem mem_products (l:List ℕ) (S:Finset ℕ) (hs:S⊆l.toFinset) : (∏p∈S,p)∈products l:=by
  induction l generalizing S with
  | nil =>
    have eq:S=∅:=by simpa using hs
    simp [eq,products]
  | cons p l ih =>
    by_cases here:p∈S
    · have sub:S.erase p⊆l.toFinset:=by
        intro q hq
        obtain ⟨ne,ms⟩:=mem_erase.mp hq
        have h:=hs ms
        simpa [List.toFinset_cons,ne] using h
      apply List.mem_append_right
      apply List.mem_map.mpr
      exact ⟨_,ih (S.erase p) sub,mul_prod_erase S id here⟩
    · have sub:S⊆l.toFinset:=by
        intro q hq
        have ne:q≠p:=fun eq=>here (eq ▸ hq)
        simpa [List.toFinset_cons,ne] using hs hq
      exact List.mem_append_left _ (ih S sub)

theorem parts (L R:List ℕ) (S:Finset ℕ) (ss:S⊆L.toFinset∪R.toFinset) :
    ∃a∈products L,∃b∈products R,(∏p∈S,p)=a*b:=by
  let A:=S∩L.toFinset
  let B:=S\L.toFinset
  have left:A⊆L.toFinset:=inter_subset_right
  have right:B⊆R.toFinset:=by
    intro p hp
    obtain ⟨ms,nl⟩:=mem_sdiff.mp hp
    exact (mem_union.mp (ss ms)).resolve_left nl
  have dj:Disjoint A B:=by
    apply disjoint_left.mpr
    intro p a b
    exact (mem_sdiff.mp b).2 (mem_inter.mp a).2
  have eq:A∪B=S:=by ext p; simp [A,B]; tauto
  exact ⟨_,mem_products L A left,_,mem_products R B right,eq ▸ prod_union dj⟩

abbrev modulus:ℕ:=49391648
def flag (k table r:ℕ):Bool:=table.testBit (r%k)
def rows (R inv:List ℕ):List (ℕ×ℕ):=(products R).zip inv

def Good (L R inv allow:List ℕ) (k table:ℕ):Prop:=
  ((rows R inv).map Prod.fst=products R) ∧
  (∀r∈rows R inv,r.1*r.2%modulus=1 ∧ r.2 < modulus ∧ flag k table r.2=false) ∧
  (∀a∈products L,flag k table (a%modulus)=false →
    ∀r∈rows R inv,a%modulus=r.2 → a*r.1∈allow)
instance (L R inv allow:List ℕ) (k table:ℕ):Decidable (Good L R inv allow k table):=by unfold Good; infer_instance

theorem sieve {L R inv allow:List ℕ} {k table:ℕ} (check:Good L R inv allow k table)
    (S:Finset ℕ) (sub:S⊆L.toFinset∪R.toFinset) (res:(∏p∈S,p)%modulus=1) : (∏p∈S,p)∈allow:=by
  obtain ⟨a,ha,b,hb,eq⟩:=parts L R S sub
  rw [eq] at res ⊢
  obtain ⟨domain,ok,rest⟩:=check
  rw [←domain] at hb
  obtain ⟨r,hr,rb⟩:=List.mem_map.mp hb
  obtain ⟨invR,lt,flagR⟩:=ok r hr
  have ri : r.1*r.2≡1 [MOD modulus]:=invR
  have ab : a*r.1≡1 [MOD modulus]:=by rw [rb]; exact res
  have congr : a≡r.2 [MOD modulus]:=calc
    a ≡ a*(r.1*r.2) [MOD modulus] := by simpa only [mul_one] using ri.symm.mul_left a
    _ ≡ r.2 [MOD modulus] := by simpa only [mul_assoc,one_mul] using ab.mul_right r.2
  have key:a%modulus=r.2:=Eq.trans congr (Nat.mod_eq_of_lt lt)
  exact rb ▸ rest a ha (key ▸ flagR) r hr key
end FermatSubsetProductSieve
#print axioms FermatSubsetProductSieve.sieve
