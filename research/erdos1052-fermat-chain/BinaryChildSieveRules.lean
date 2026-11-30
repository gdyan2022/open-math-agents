import BinaryModularPower
import BinaryRank56Context
import FermatSubsetProductSieve

/-! Finite checks for the successors of the two clean binary roots. -/
namespace FermatWindowSuccessorSieve
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow FermatSubsetProductSieve
def availableSmall (Y P:Finset ℕ):Finset ℕ:=
  ((front ∪ P.filter (·≤100000000000000)).filter (fun r=>∀p∈Y,¬r∣p+1))

theorem monotoneSmall {X Y P:Finset ℕ} (h:Bounds X Y P): availableSmall X X⊆availableSmall Y P:=by
  intro p hp
  obtain ⟨mem,openP⟩:=mem_filter.mp hp
  refine mem_filter.mpr ⟨?_,fun q hq=>openP q (h.lower hq)⟩
  rcases mem_union.mp mem with t|t
  · exact mem_union_left _ t
  · exact mem_union_right _ (mem_filter.mpr ⟨h.upper (mem_filter.mp t).1,(mem_filter.mp t).2⟩)

def allowed : List ℕ := [1,14708570513244483457,397480126757985627188066209]

def restricted (X:Finset ℕ) : Prop := ∀S⊆availableSmall X X,(∏p∈S,p)%modulus=1 → (∏p∈S,p)∈allowed

theorem pass_box {X Y P A:Finset ℕ} (h:Bounds X Y P) (sub:availableSmall Y P⊆A)
    (allowedA:∀S⊆A,(∏p∈S,p)%modulus=1 → (∏p∈S,p)∈allowed) : restricted X :=
  fun S hs key=>allowedA S ((hs.trans (monotoneSmall h)).trans sub) key

theorem checkA {L R inv : List ℕ} {k table:ℕ} {A:Finset ℕ} (split:A⊆L.toFinset∪R.toFinset)
    (ok:Good L R inv allowed k table):∀S⊆A,(∏p∈S,p)%modulus=1 → (∏p∈S,p)∈allowed :=
  fun S hs res=>sieve ok S (hs.trans split) res

private theorem check_mod {q d:ℕ} (bound:d<16^12) (test:¬q ∣ FermatK4RadixPower.run q 65536 12 d+1) :
    ¬q ∣ 65536^d+1:=by
  intro dv
  apply test
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have hh:((65536^d+1:ℕ):ZMod q)=0:=(ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at hh ⊢
  rwa [FermatK4RadixPower.correct _ _ _ _ bound]

theorem mismatch {q d v:ℕ} (high:1<q) (eq:q+1=2*v) (mem:v∈allowed)
    (idx:d=1543489 ∨ d=8039*1543489) : ¬q ∣ 65536^d+1:=by
  have pos:0<v:=by omega
  have qEq:q=2*v-1:=by omega
  subst q
  rcases idx with rfl|rfl
  · apply check_mod (by decide)
    exact (show ∀u∈allowed,1<2*u-1 → ¬(2*u-1)∣FermatK4RadixPower.run (2*u-1) 65536 12 1543489+1 by decide +kernel) v mem high
  · apply check_mod (by decide)
    exact (show ∀u∈allowed,1<2*u-1 → ¬(2*u-1)∣FermatK4RadixPower.run (2*u-1) 65536 12 (8039*1543489)+1 by decide +kernel) v mem high
end FermatWindowSuccessorSieve
