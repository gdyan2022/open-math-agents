import FermatSevenDivisorFamily

/-! The single and double prime counts at the seven-sieved cutoffs. -/
namespace FermatSevenDivisorCount
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatSymbolicMixedRoots
open FermatFixed8039BinaryBlocks (rank)

private theorem labels {D P:Finset ℕ} (find:∀d∈D,∃p∈P,rank p=d):D.card≤P.card:=by
  classical
  let pick (d:ℕ):ℕ:=if dm:d∈D then (find d dm).choose else 0
  have spec {d:ℕ} (dm:d∈D):pick d∈P ∧ rank (pick d)=d:=by
    simp only [pick,dif_pos dm]
    exact (find d dm).choose_spec
  apply card_le_card_of_injOn pick (fun _ dm=>(spec dm).1)
  intro d dm e em eq
  exact (spec dm).2.symm.trans ((congrArg rank eq).trans (spec em).2)

theorem count {n u m t:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)) (shape:m=12408108071*t)
    (j:ℕ):
    let S:=t.divisors.filter (fun (s:ℕ) => j ≤ s.primeFactorsList.length)
    S.card≤((roots n u).filter (fun p=>10^(1648*4^j)<p)).card ∧
    2*S.card≤((roots n u).filter (fun p=>10^(167*4^j)<p)).card:=by
  classical
  let S:=t.divisors.filter (fun (s:ℕ) => j ≤ s.primeFactorsList.length)
  let A:=S.image (fun s=>12408108071*s)
  let B:=S.image (fun s=>1543489*s)
  let P:=(roots n u).filter (fun p=>10^(1648*4^j)<p)
  let Q:=(roots n u).filter (fun p=>10^(167*4^j)<p)
  have ac:A.card=S.card:=card_image_of_injective S (fun _ _ eq=>by omega)
  have bc:B.card=S.card:=card_image_of_injective S (fun _ _ eq=>by omega)
  have dis:Disjoint A B:=by
    apply disjoint_left.mpr
    intro d am bm
    obtain ⟨a,_,ae⟩:=mem_image.mp am
    obtain ⟨b,bs,be⟩:=mem_image.mp bm
    exact FermatPartnerDivisorFamily.separate h bad shape (Nat.dvd_of_mem_divisors (mem_filter.mp bs).1) (ae.trans be.symm)
  have bounds {s:ℕ} (sm:s∈S):
      (∃p∈P,rank p=12408108071*s) ∧ (∃p∈Q,rank p=1543489*s):=by
    obtain ⟨dv,lo⟩:=mem_filter.mp sm
    obtain ⟨⟨p,pm,ph⟩,⟨q,qm,qh⟩⟩:=FermatSevenDivisorFamily.both h bad shape (Nat.dvd_of_mem_divisors dv)
    have four:=Nat.pow_le_pow_right (by decide : 0<(4:ℕ)) lo
    have step (c:ℕ):10^(c*4^j)≤(10:ℕ)^(c*4^s.primeFactorsList.length):=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ four)
    exact ⟨⟨p,mem_filter.mpr ⟨(mem_filter.mp pm).1,(step _).trans_lt ph⟩,(mem_filter.mp pm).2⟩,
           ⟨q,mem_filter.mpr ⟨(mem_filter.mp qm).1,(step _).trans_lt qh⟩,(mem_filter.mp qm).2⟩⟩
  have lift (d:ℕ) (am:d∈A):∃p∈P,rank p=d:=by
    obtain ⟨a,sm,rfl⟩:=mem_image.mp am
    exact (bounds sm).1
  have single:=labels lift
  have less:10^(167*4^j)≤(10:ℕ)^(1648*4^j):=Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide))
  have double:(A∪B).card≤Q.card:=by
    apply labels
    intro d dm
    rcases mem_union.mp dm with am|bm
    · obtain ⟨p,pm,phase⟩:=lift d am
      exact ⟨p,mem_filter.mpr ⟨(mem_filter.mp pm).1,less.trans_lt (mem_filter.mp pm).2⟩,phase⟩
    · obtain ⟨a,sm,rfl⟩:=mem_image.mp bm
      exact (bounds sm).2
  rw [card_union_of_disjoint dis,ac,bc,←two_mul] at double
  exact ⟨ac ▸ single,double⟩

set_option exponentiation.threshold 2000 in
theorem all {n u m t:ℕ} (h:Branch n u m) (bad:¬Squarefree (seed n)) (shape:m=12408108071*t):
    t.divisors.card≤((roots n u).filter (fun p=>10^1648<p)).card ∧
    2*t.divisors.card≤((roots n u).filter (fun p=>10^167<p)).card:=by
  simpa using count h bad shape 0

end FermatSevenDivisorCount
#print axioms FermatSevenDivisorCount.count
#print axioms FermatSevenDivisorCount.all
