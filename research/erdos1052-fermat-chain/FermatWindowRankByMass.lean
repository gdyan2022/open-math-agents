import FermatWindowRankByPrefix
import LowBinaryRankBounds

/-! Compare the product of all residual components with the independently
proved binary-seed and two-adic lower bound for the entire integer. -/
namespace FermatWindowRankByMass
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatWindowRankByPrefix
open FermatAdaptiveSeparation
open FermatResidualActual (weight)
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933

theorem reduced {n y m W J K c H L:ℕ} (h:Branch n y m) (ne:y≠65537)
    (ey:Even (n.factorization y)) (ez:Even (n.factorization 65537)) (wide:19423≤W)
    (frac:∃N d:ℕ,0<d ∧ d≤2^K ∧
      (∏p∈smallPrimes n y W,FermatAdaptiveSeparation.unit p)=FermatAdaptiveSeparation.ratio N d)
    (number:(smallPrimes n y W).card≤H) (bits:W≤2^L) (scale:2*(J+2)≤2^c)
    (room:H*L+(K+c)*(2^(J+2)-1)≤3*n.factorization 2+34-(H+J)) :
    J≤(far n y W).card:=by
  let P:=ordinary n {65537,y}
  let F:=smallPrimes n y W
  let U:=n.primeFactors\F
  let R:=J+2
  have sub:F⊆P:=filter_subset _ _
  have raw:F⊆n.primeFactors:=fun _ hf=>mem_of_mem_erase (mem_filter.mp (sub hf)).1
  have split:P\F⊆far n y W:=by
    intro p hp
    obtain ⟨po,no⟩:=mem_sdiff.mp hp
    have high:W<p:=by by_contra! low; exact no (mem_filter.mpr ⟨po,low⟩)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨po,fun mc=>(not_le_of_gt high)
      (((by decide : ∀r∈core,r≤19423) p mc).trans wide)⟩,high⟩
  by_contra! low
  have card:=card_sdiff_add_card_eq_card sub
  have outsideSize:=card_le_card split
  have count:P.card+3≤R+F.card:=by dsimp only [R]; omega
  have rankP:P.card≤H+J:=by change F.card≤H at number; omega
  obtain ⟨N,d,dp,db,pr⟩:=frac
  obtain ⟨_,cap,pos,eq⟩:=FermatPrefixComponent.prepare h F sub (le_refl P.card) count pr
  change U.card≤R at cap
  obtain ⟨T,st,ct,pb⟩:=UnitarySelectedComponents.select dp db cap pos eq U.card le_rfl
  have tu:T=U:=Finset.eq_of_subset_of_card_le st ct.ge
  rw [tu] at pb
  have cost:2*R*2^K≤2^(K+c):=by
    rw [Nat.add_comm K c,pow_add]
    exact Nat.mul_le_mul_right _ scale
  have um:(∏p∈U,weight n p)≤2^((K+c)*(2^R-1)):=by
    rw [pow_mul]
    exact (pb.trans (Nat.pow_le_pow_left cost _)).trans
      (Nat.pow_le_pow_right (by positivity) (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) cap) 1))
  have weightOne {p:ℕ} (hp:p∈F):weight n p=p:=by
    have no:=(mem_filter.mp (sub hp)).2
    have e:=FermatK4CutoffPrimes.simple h (raw hp) (prime (sub hp)).2
      (fun he=>no (by simp [he])) (fun he=>no (by simp [he]))
    simp only [weight,e,pow_one]
  have fm:(∏p∈F,weight n p)≤2^(H*L):=by
    calc _ ≤ ∏_p∈F,2^L := prod_le_prod' (fun _ hp=>(weightOne hp).le.trans ((mem_filter.mp hp).2.trans bits))
         _ = (2^L)^F.card := by simp
         _ ≤ (2^L)^H := Nat.pow_le_pow_right (by positivity) number
         _ = 2^(H*L) := by rw [←pow_mul,Nat.mul_comm L]
  have upper:n≤2^(H*L+(K+c)*(2^R-1)):=by
    rw [pow_add,mul_comm]
    exact (Nat.prod_primeFactors_pow_factorization h.perfect.2.ne').le.trans
      ((prod_sdiff (f:=weight n) raw).symm.le.trans (Nat.mul_le_mul um fm))
  have br:(roots n y).card≤H+J:=
    (card_le_card (show roots n y⊆P from fun _ hp=>(mem_sdiff.mp (mem_filter.mp hp).1).1)).trans rankP
  have lower:=FermatBinaryPartition.lower h ne ey ez
  have ratio:H*L+(K+c)*(2^R-1)≤3*n.factorization 2+34-(roots n y).card:=
    room.trans (Nat.sub_le_sub_left br _)
  exact (not_le_of_gt lower) (upper.trans (Nat.pow_le_pow_right (by decide) ratio))

end FermatWindowRankByMass
#print axioms FermatWindowRankByMass.reduced
