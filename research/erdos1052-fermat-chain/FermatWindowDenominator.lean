import BinaryPrefixComponentBound

/-! One distinct numerator factor cancels one denominator prime for
each selected ordinary parent that has an ordinary child in the prefix. -/
namespace FermatWindowDenominator
open Finset FermatAdaptiveSeparation

theorem cancel {F pure:Finset ℕ} {W H:ℕ} (pos:∀p∈F,0<p) (cap:∀p∈F,p≤W)
    (wp:0<W) (hp:pure.card≤H)
    (children:∀p∈F,p∉pure → ∃q∈F,q∣p+1)
    (unique:∀p∈F,∀t∈F,∀q∈F,q∣p+1 → q∣t+1 → p=t):
    ∃N d:ℕ,0<d ∧ d≤W^H ∧ (∏p∈F,unit p)=ratio N d:=by
  classical
  let P:=F\pure
  let pick (p:ℕ):ℕ:=if v:p∈P then (children p (mem_sdiff.mp v).1 (mem_sdiff.mp v).2).choose else 0
  have spec {p:ℕ} (v:p∈P) : pick p∈F ∧ pick p∣p+1:=by
    simp only [pick,dif_pos v]
    exact (children p (mem_sdiff.mp v).1 (mem_sdiff.mp v).2).choose_spec
  have inj:Set.InjOn pick P:=by
    intro a am b bm eq
    exact unique a (mem_sdiff.mp am).1 b (mem_sdiff.mp bm).1 (pick a) (spec am).1 (spec am).2 (eq ▸ (spec bm).2)
  let I:=P.image pick
  have sub:I⊆F:=by
    intro q hq
    obtain ⟨p,mp,rfl⟩:=mem_image.mp hq
    exact (spec mp).1
  let T:=F\I
  have size:T.card ≤ H:=by
    have a:=card_sdiff_add_card_eq_card sub
    have b:=card_sdiff_add_card_eq_card (show P⊆F from sdiff_subset)
    have e:I.card=P.card:=card_image_of_injOn inj
    have s:F\P⊆pure:=by
      intro q hq
      by_contra missing
      exact (mem_sdiff.mp hq).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hq).1,missing⟩)
    have sc:=(card_le_card s).trans hp
    dsimp only [T]; omega
  let D:=∏q∈T,q
  let C:=∏q∈I,q
  have cp:0<C:=prod_pos (fun q mq=>pos q (sub mq))
  have dp:0<D:=prod_pos (fun q mq=>pos q (mem_sdiff.mp mq).1)
  have div:C∣∏p∈F,(p+1):=by
    have e:C=∏p∈P,pick p:=prod_image (f:=id) inj
    rw [e]
    exact (prod_dvd_prod_of_dvd pick (fun p=>p+1) (fun p mp=>(spec mp).2)).trans
      (prod_dvd_prod_of_subset P F (fun p=>p+1) sdiff_subset)
  obtain ⟨N,num⟩:=div
  have den:D*C=∏p∈F,p:=prod_sdiff (f:=id) sub
  refine ⟨N,D,dp,?_,?_⟩
  · calc D ≤ ∏_p∈T,W :=prod_le_prod' (fun p mp=>cap p (mem_sdiff.mp mp).1)
         _ = W^T.card :=by simp
         _ ≤ W^H:=Nat.pow_le_pow_right wp size
  · have frac:(∏p∈F,unit p)=((∏p∈F,(p+1):ℕ):ℚ)/((∏p∈F,p:ℕ):ℚ):=by
      push_cast
      rw [←prod_div_distrib]
      apply prod_congr rfl
      intro p mp
      have nz:(p:ℚ)≠0:=by exact_mod_cast (pos p mp).ne'
      simp only [unit]
      field_simp
    rw [frac,num,←den,ratio]
    push_cast
    have c:(C:ℚ)≠0:=by exact_mod_cast cp.ne'
    have d:(D:ℚ)≠0:=by exact_mod_cast dp.ne'
    field_simp
end FermatWindowDenominator
#print axioms FermatWindowDenominator.cancel
