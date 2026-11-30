import FermatPartnerDivisorFamily

/-! Distinct divisors of the cofactor produce two disjoint sets of large
binary prime factors. The bound also counts divisors with multiplicity
length above any specified level. -/
namespace FermatPartnerDivisorCount
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatSymbolicMixedRoots
open FermatFixed8039BinaryBlocks (rank)

theorem count {n u m t:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)) (shape:m=12408108071*t)
    (j:ℕ):2*(t.divisors.filter (fun (s:ℕ) => j ≤ s.primeFactorsList.length)).card ≤
    ((roots n u).filter (fun p=>10^(162*4^j)<p)).card:=by
  classical
  let S:=t.divisors.filter (fun (s:ℕ) => j ≤ s.primeFactorsList.length)
  let P:=(roots n u).filter (fun p=>10^(162*4^j)<p)
  let A:=S.image (fun s=>12408108071*s)
  let B:=S.image (fun s=>1543489*s)
  have dis:Disjoint A B:=by
    apply disjoint_left.mpr
    intro d am bm
    obtain ⟨a,_,ae⟩:=mem_image.mp am
    obtain ⟨b,bs,be⟩:=mem_image.mp bm
    exact FermatPartnerDivisorFamily.separate h bad shape (Nat.dvd_of_mem_divisors (mem_filter.mp bs).1) (ae.trans be.symm)
  have ac:A.card=S.card:=card_image_of_injective S (fun _ _ eq=>by omega)
  have bc:B.card=S.card:=card_image_of_injective S (fun _ _ eq=>by omega)
  have find (d:ℕ) (dm:d∈A∪B):∃p∈P,rank p=d:=by
    rcases mem_union.mp dm with left|right
    · obtain ⟨a,am,rfl⟩:=mem_image.mp left
      obtain ⟨ap,lo⟩:=mem_filter.mp am
      obtain ⟨p,pp,large⟩:=FermatPrimitiveMultiplierGrowth.divisor h bad shape (Nat.dvd_of_mem_divisors ap)
      have lower:=Nat.pow_le_pow_right (by decide : 0<(4:ℕ)) lo
      have exp:=Nat.mul_le_mul (by decide : 162≤1577) lower
      have bound:=Nat.pow_le_pow_right (by decide : 0<(10:ℕ)) exp
      exact ⟨p,mem_filter.mpr ⟨(mem_filter.mp pp).1,bound.trans_lt large⟩,(mem_filter.mp pp).2⟩
    · obtain ⟨a,am,rfl⟩:=mem_image.mp right
      obtain ⟨ap,lo⟩:=mem_filter.mp am
      obtain ⟨p,pp,large⟩:=FermatPartnerDivisorFamily.partner h bad shape (Nat.dvd_of_mem_divisors ap)
      have lower:=Nat.pow_le_pow_right (by decide : 0<(4:ℕ)) lo
      have exp:=Nat.mul_le_mul_left 162 lower
      have bound:=Nat.pow_le_pow_right (by decide : 0<(10:ℕ)) exp
      exact ⟨p,mem_filter.mpr ⟨(mem_filter.mp pp).1,bound.trans_lt large⟩,(mem_filter.mp pp).2⟩
  let choose (d:ℕ):ℕ:=if dm:d∈A∪B then (find d dm).choose else 0
  have spec {d:ℕ} (dm:d∈A∪B):choose d∈P ∧ rank (choose d)=d:=by
    simp only [choose,dif_pos dm]
    exact (find d dm).choose_spec
  have inf:(A∪B).card≤P.card:=by
    apply card_le_card_of_injOn choose (fun _ sm=>(spec sm).1)
    intro a am b bm eq
    exact (spec am).2.symm.trans ((congrArg rank eq).trans (spec bm).2)
  rw [card_union_of_disjoint dis,ac,bc,←two_mul] at inf
  exact inf

theorem all {n u m t:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)) (shape:m=12408108071*t):
    2*t.divisors.card ≤ ((roots n u).filter (fun p=>10^162<p)).card:=by
  simpa using count h bad shape 0

end FermatPartnerDivisorCount
#print axioms FermatPartnerDivisorCount.count
#print axioms FermatPartnerDivisorCount.all
