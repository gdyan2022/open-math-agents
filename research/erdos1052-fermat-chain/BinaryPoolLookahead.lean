import BinaryComponentLookahead
import BinaryOrdinaryPoolCheck

/-! A finite lower bound for the next available ordinary prime also bounds
the weight of every remaining component when the three special powers
already exceed the cutoff. -/
namespace FermatPoolLookahead
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatAdaptiveSeparation (unit ratio)
open FermatResidualActual (weight)
open FermatOrdinaryPool (Window)
open FermatFixedPoolActual (selected)

theorem rule {w : Window} {n m J A L R N d : ℕ} (h : Branch n w.y m)
    (legal : selected n w.pool.toFinset⊆outside n w.y)
    (complete : ∀p∈outside n w.y,p≤w.B → p∈w.pool)
    (heavy : ∀p∈({2,65537,w.y}:Finset ℕ),w.B+1≤weight n p)
    (few : (ordinary n {65537,w.y}).card≤J) (minA : A≤n.factorization 2)
    (Y P : Finset ℕ) (box : FermatFixedBox.Bounds (selected n w.pool.toFinset) Y P)
    (lp : 0<L) (rangeL : L≤w.B+1) (candidates : ∀p∈P\Y,L≤p)
    (count : J+3≤R+(core∪Y).card) (dp : 0<d) (num : (∏p∈core∪Y,unit p)=ratio N d)
    (steps : List ℕ) (test : FermatComponentLookahead.check A L R d (ratio N d) steps=true) : False := by
  let F:=core∪Y
  have sub : F⊆ordinary n {65537,w.y} := union_subset (base h) (fun _ mp=>(mem_sdiff.mp (legal (box.lower mp))).1)
  obtain ⟨bin,sz,_,perfect⟩:=FermatPrefixComponent.prepare h F sub few count num
  have all (p : ℕ) (mp : p∈n.primeFactors\F) : L≤weight n p := by
    obtain ⟨mem,off⟩:=mem_sdiff.mp mp
    by_cases special : p∈({2,65537,w.y}:Finset ℕ)
    · exact rangeL.trans (heavy p special)
    have b : p≠2 := fun eq=>special (eq ▸ (by simp))
    have z : p≠65537 := fun eq=>special (eq ▸ (by simp))
    have y : p≠w.y := fun eq=>special (eq ▸ (by simp))
    have pm : p∈outside n w.y := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨b,mem⟩,by simp [z,y]⟩,
      fun v=>off (mem_union_left _ v)⟩
    simp only [weight,simple h mem b y z,pow_one]
    by_cases low : p≤w.B
    · have inX : p∈selected n w.pool.toFinset := mem_filter.mpr ⟨List.mem_toFinset.mpr (complete p pm low),mem⟩
      exact candidates p (mem_sdiff.mpr ⟨box.upper inX,fun v=>off (mem_union_right _ v)⟩)
    · omega
  exact FermatComponentLookahead.impossible steps test lp all bin rfl minA dp (le_refl _) sz (le_refl _) perfect

end FermatPoolLookahead
#print axioms FermatPoolLookahead.rule
