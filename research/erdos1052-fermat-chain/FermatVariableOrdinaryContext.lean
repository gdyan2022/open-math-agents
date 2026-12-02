import FermatVariableOrdinaryMass
import FermatRankMassLookahead
import BinaryRank56Initial
import BinaryRank56Context
import BinarySource8039Complete

/-! The middle-window case tree may use either a vacant interval in its
finite pool or the exact prefix abundance to bound the next component. -/
namespace FermatVariableOrdinaryContext
open Finset FermatFixedBox FermatFixedPoolActual FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatFixed8039Phase (y)
open FermatRank56Midwindow (w)
open FermatAdaptiveSeparation (unit ratio)
open FermatResidualActual (weight)

structure Context (J v A M:ℕ) (X:Finset ℕ) extends FermatRank56Midwindow.Context J X where
  finish : ∀Y P:Finset ℕ,Bounds X Y P → ∀L R N d:ℕ,∀steps:List ℕ,0<L →
    ((L≤3000000000000001 ∧ ∀p∈P\Y,L≤p) ∨ (1<L ∧ 2<ratio N d*unit (L-1))) →
    J+3≤R+(core∪Y).card → 0<d → (∏p∈core∪Y,unit p)=ratio N d →
    FermatErasedProductBound.check A L R d (2^v) (ratio N d) steps=true → False
  completeState : ∀xs : List ℕ, Bounds X xs.toFinset xs.toFinset →
    (∀{n m : ℕ}, Branch n y m → ¬Squarefree (seed n) → M≤n.factorization 2 → (ordinary n {65537,y}).card≤J →
      FermatNextOrdinaryState.State n xs 3000000000000000 → False) → False

set_option maxRecDepth 12000 in
theorem context {n m J v A M:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (high:M≤n.factorization 2) (few:(ordinary n {65537,y}).card≤J) (vb:52*J≤v) (ac:A+38+J≤2*M) : Context J v A M (selected n w.pool.toFinset):=by
  have complete {n' m':ℕ} (hb:Branch n' 1543489 m') (p:ℕ) (pm:p∈outside n' 1543489)
      (pb:p≤w.B):p∈w.pool:=FermatRank56Midwindow.covers
    (FermatSource8039Window.complete hb p pm (by change p≤3000000000000000 at pb; omega)) pb
  refine ⟨FermatRank56Midwindow.context complete h bad few,?_,?_⟩
  rotate_left
  ·
    intro xs bound no
    apply no h bad high few
    constructor
    · intro p mem
      exact FermatRank56Midwindow.legal h (bound.lower (List.mem_toFinset.mpr mem))
    · intro p pm lim
      have nf := mem_of_mem_erase (mem_filter.mp (mem_sdiff.mp pm).1).1
      exact List.mem_toFinset.mp (bound.upper (mem_filter.mpr
        ⟨List.mem_toFinset.mpr (complete h p pm lim),nf⟩))
  intro Y P box L R N d steps lp lower count dp num check
  let F:=core∪Y
  let U:=n.primeFactors\F
  have legal:=FermatRank56Midwindow.legal h
  have sub:F⊆ordinary n {65537,y}:=union_subset (base h) (fun _ pm=>(mem_sdiff.mp (legal (box.lower pm))).1)
  have raw:F⊆n.primeFactors:=fun _ hf=>mem_of_mem_erase (mem_filter.mp (sub hf)).1
  obtain ⟨_,sz,pos,perfect⟩:=FermatPrefixComponent.prepare h F sub few count num
  change U.card≤R at sz
  have weights:∀p∈F,weight n p=p:=by
    intro p mp
    have out:=(mem_filter.mp (sub mp)).2
    have simple:=FermatK4CutoffPrimes.simple h (raw mp) (prime (sub mp)).2
      (fun e=>out (by simp [e])) (fun e=>out (by simp [e]))
    simp only [weight,simple,pow_one]
  have small:∀p∈F,p≤2^52:=by
    intro p mp
    rcases mem_union.mp mp with c|yp
    · exact ((by decide : ∀q∈core,q≤19423) p c).trans (by decide)
    · have pool:=List.mem_toFinset.mp (mem_filter.mp (box.lower yp)).1
      exact ((by decide +kernel : ∀q∈w.pool,q≤3000000000000000) p pool).trans (by decide)
  have prod:(∏p∈F,weight n p)≤2^v:=by
    calc _ ≤ ∏_p∈F,2^52 := prod_le_prod' (fun p mp=>(weights p mp).le.trans (small p mp))
         _ = (2^52)^F.card := by simp
         _ = 2^(52*F.card) := (pow_mul _ _ _).symm
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have := (card_le_card sub).trans few; omega)
  have large:=FermatVariablePrefixMass.bound h M high few sub prod ac
  have all:∀p∈U,L≤weight n p:=by
    rcases lower with ⟨rangeL,candidates⟩|⟨gt,test⟩
    · obtain ⟨ab,yb,zb⟩:=FermatFixed8039Box.powers h bad
      have heavy:∀p∈({2,65537,y}:Finset ℕ),3000000000000001≤weight n p:=by
        intro p hit
        simp only [mem_insert,mem_singleton] at hit
        rcases hit with rfl|rfl|rfl
        · exact (by decide : 3000000000000001≤2^128).trans (Nat.pow_le_pow_right (by decide) ab)
        · exact (by decide : 3000000000000001≤65537^16).trans (Nat.pow_le_pow_right (by decide) yb)
        · exact (by decide : 3000000000000001≤y^8).trans (Nat.pow_le_pow_right (by decide) zb)
      intro p mp
      obtain ⟨mem,off⟩:=mem_sdiff.mp mp
      by_cases special:p∈({2,65537,y}:Finset ℕ)
      · exact rangeL.trans (heavy p special)
      have b:p≠2:=fun e=>special (e ▸ (by simp))
      have z:p≠65537:=fun e=>special (e ▸ (by simp))
      have partner:p≠y:=fun e=>special (e ▸ (by simp))
      have pm:p∈outside n y:=mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨b,mem⟩,by simp [partner,z]⟩,
        fun v=>off (mem_union_left _ v)⟩
      simp only [weight,FermatK4CutoffPrimes.simple h mem b partner z,pow_one]
      by_cases sm:p≤3000000000000000
      · have inside:p∈selected n w.pool.toFinset:=mem_filter.mpr ⟨List.mem_toFinset.mpr (complete h p pm sm),mem⟩
        exact candidates p (mem_sdiff.mpr ⟨box.upper inside,fun v=>off (mem_union_right _ v)⟩)
      · omega
    · exact FermatRankMassLookahead.abundance_floor pos perfect gt test
  exact FermatErasedProductBound.impossible steps check lp all large dp (le_refl d) sz (le_refl _) perfect

end FermatVariableOrdinaryContext
#print axioms FermatVariableOrdinaryContext.context
