import BinaryPrefixComponentBound
import HighIndexOrdinaryWindows

/-! A denominator bound for the ordinary-prime prefix up to a cutoff
forces a lower bound on the number of ordinary primes exceeding it. -/
namespace FermatWindowRankByPrefix
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatAdaptiveSeparation
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933

def smallPrimes (n y W:ℕ):Finset ℕ := (ordinary n {65537,y}).filter (·≤W)
def far (n y W:ℕ):Finset ℕ := (outside n y).filter (fun p=>W<p)

theorem reduced {n y m W J K c:ℕ} (h:Branch n y m) (wide:19423≤W)
    (frac:∃N d:ℕ,0<d ∧ d≤2^K ∧
      (∏p∈smallPrimes n y W,unit p)=ratio N d)
    (scale:2*(J+2)≤2^c) (room:(K+c)*2^(J+1)<n.factorization 2) :
    J≤(far n y W).card:=by
  let P:=ordinary n {65537,y}
  let F:=smallPrimes n y W
  have sub:F⊆P:=filter_subset _ _
  have split:P\F=far n y W:=by
    ext p
    constructor
    · intro mp
      obtain ⟨po,no⟩:=mem_sdiff.mp mp
      have high:W<p:=by
        by_contra! le
        exact no (mem_filter.mpr ⟨po,le⟩)
      have ext:p∉core:=fun mc=>(not_le_of_gt high)
        (((by decide : ∀r∈core,r≤19423) p mc).trans wide)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨po,ext⟩,high⟩
    · intro mp
      obtain ⟨out,high⟩:=mem_filter.mp mp
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp out).1,fun mf=>(not_le_of_gt high) (mem_filter.mp mf).2⟩
  have card:=card_sdiff_add_card_eq_card sub
  rw [split] at card
  obtain ⟨N,d,dp,db,num⟩:=frac
  by_contra! low
  have total:P.card+3≤(J+2)+F.card:=by omega
  have bound:2*(J+2)*d≤2^(K+c):=by
    rw [Nat.add_comm K c,pow_add]
    exact Nat.mul_le_mul scale db
  have lim:=FermatPrefixComponent.estimate h F sub (le_refl P.card) total dp num bound
  change n.factorization 2≤(K+c)*2^(J+2-1) at lim
  rw [show J+2-1=J+1 by omega] at lim
  exact (not_le_of_gt room) lim

theorem from_pool {n y m W J k L c:ℕ} (pool:List ℕ) (h:Branch n y m) (wide:19423≤W)
    (complete:∀p∈outside n y,p≤W → p∈pool) (count:pool.length≤k)
    (bits:W≤2^L) (scale:2*(J+2)≤2^c)
    (room:((10+k)*L+c)*2^(J+1)<n.factorization 2) : J≤(far n y W).card:=by
  let F:=smallPrimes n y W
  have pos:∀p∈F,0<p:=fun _ hp=>(prime (mem_filter.mp hp).1).1.pos
  have sub:F⊆core∪pool.toFinset:=by
    intro p hp
    obtain ⟨po,cap⟩:=mem_filter.mp hp
    by_cases mc:p∈core
    · exact mem_union_left _ mc
    · exact mem_union_right _ (List.mem_toFinset.mpr (complete p (mem_sdiff.mpr ⟨po,mc⟩) cap))
  have card:F.card≤10+k:=by
    have coreCard:core.card=10:=by decide +kernel
    have := (card_le_card sub).trans (card_union_le _ _)
    have := List.toFinset_card_le pool
    omega
  have db:FermatFinitePrefix.den F≤2^((10+k)*L):=by
    calc
      (∏p∈F,p) ≤ ∏_p∈F,2^L := prod_le_prod' (fun _ hp=>(mem_filter.mp hp).2.trans bits)
      _ = (2^L)^F.card := by simp
      _ ≤ (2^L)^(10+k) := Nat.pow_le_pow_right (by positivity) card
      _ = 2^((10+k)*L) := by rw [←pow_mul,Nat.mul_comm L]
  exact reduced h wide ⟨_,_,prod_pos pos,db,FermatFinitePrefix.prefix_ratio F pos⟩ scale room

end FermatWindowRankByPrefix
#print axioms FermatWindowRankByPrefix.reduced
#print axioms FermatWindowRankByPrefix.from_pool
