import FermatFixedPoolSmooth

/-! Above a covered cutoff, the leaves of the remaining ordinary-prime
forest either spend a distinct available ordinary prime, or have pure
successor with odd prime factors among the two repeated primes. -/
namespace FermatFixedPoolForest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052 (forestLeafBound)

def ratio (P:Finset ℕ) : ℚ := ∏p∈P,(1+1/(p:ℚ))
def budget (B slots:ℕ) (pureCost:ℚ) : ℚ := 2*(slots:ℚ)/((B:ℚ)+1)+pureCost

theorem bound (P A:Finset ℕ) {B z y:ℕ} (data:∀p∈P,p.Prime ∧ p≠2 ∧ B<p)
    (ordinary:∀p∈P,∀q∈P,∀r∈P∪A,r∣p+1 → r∣q+1 → p=q)
    (cover:∀p∈P,(∀r∈P,¬r∣p+1) → ∀r:ℕ,r.Prime → r≠2 → r∣p+1 → r=z ∨ r=y ∨ r∈A)
    {pureCost:ℚ} (smooth:∀T:Finset ℕ,(∀p∈T,B<p) → (∀p∈T,p%2=1) →
      (∀p∈T,∀r:ℕ,r.Prime → r≠2 → r∣p+1 → r=z ∨ r=y) → (∑p∈T,2/((p:ℚ)+1))≤pureCost)
    (small:budget B A.card pureCost<1) : ratio P*(1-budget B A.card pureCost)≤1 := by
  classical
  let child (C:Finset ℕ) (p:ℕ):=∃r∈C,r∣p+1
  let pick (C:Finset ℕ) (p:ℕ):=if h:child C p then h.choose else 0
  have spec {C:Finset ℕ} {p:ℕ} (h:child C p) : pick C p∈C ∧ pick C p∣p+1:=by
    dsimp only [pick]; rw [dif_pos h]; exact h.choose_spec
  have inject {C T:Finset ℕ} (c:C⊆P∪A) (t:T⊆P) (edges:∀p∈T,child C p) : Set.InjOn (pick C) T:=by
    intro p pm q qm same
    have x:=spec (edges p pm)
    have u:=spec (edges q qm)
    exact ordinary p (t pm) q (t qm) _ (c x.1) x.2 (same ▸ u.2)
  let I:=P.filter (child P)
  let L:=P\I
  let K:=L.filter (child A)
  let H:=L\K
  have si:I⊆P:=filter_subset _ _
  have sl:L⊆P:=sdiff_subset
  have sk:K⊆L:=filter_subset _ _
  have sh:H⊆L:=sdiff_subset
  have ci (p:ℕ) (hp:p∈I):child P p:=(mem_filter.mp hp).2
  have ck (p:ℕ) (hp:p∈K):child A p:=(mem_filter.mp hp).2
  have high (p:ℕ) (hp:p∈L):B<p:=(data p (sl hp)).2.2
  have leaf (p:ℕ) (hp:p∈L) (r:ℕ) (hr:r∈P) (hit:r∣p+1):False:=
    (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨sl hp,r,hr,hit⟩)
  have size:K.card≤A.card:=card_le_card_of_injOn (pick A) (fun p hp=>(spec (ck p hp)).1)
    (inject subset_union_right (sk.trans sl) ck)
  have paid : (∑p∈K,2/((p:ℚ)+1))≤2*(A.card:ℚ)/((B:ℚ)+1):=by
    calc _ ≤ ∑_p∈K,(2:ℚ)/((B:ℚ)+1) := sum_le_sum (fun p hp=>by
           have big:(B:ℚ)<p:=by exact_mod_cast high p (sk hp)
           exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith))
         _ = (K.card:ℚ)*(2/((B:ℚ)+1)) := by simp
         _ ≤ (A.card:ℚ)*(2/((B:ℚ)+1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
         _ = _ := by ring
  have pure:=smooth H (fun p hp=>high p (sh hp))
    (fun p hp=>(data p (sl (sh hp))).1.eq_two_or_odd.resolve_left (data p (sl (sh hp))).2.1) (by
      intro p hp r pr n2 dv
      rcases cover p (sl (sh hp)) (leaf p (sh hp)) r pr n2 dv with rz|ry|ra
      · exact Or.inl rz
      · exact Or.inr ry
      · exact ((mem_sdiff.mp hp).2 (mem_filter.mpr ⟨sh hp,r,ra,dv⟩)).elim)
  have mass:(∑p∈L,2/((p:ℚ)+1))≤budget B A.card pureCost:=by
    have eq:(∑p∈H,2/((p:ℚ)+1))+(∑p∈K,2/((p:ℚ)+1))=∑p∈L,2/((p:ℚ)+1):=sum_sdiff sk
    unfold budget
    linarith only [eq,pure,paid]
  have b:=forestLeafBound P I si (pick P) (fun p hp=>(data p hp).1.two_le)
    (fun p hp=>(spec (ci p hp)).1) (inject subset_union_left si ci)
    (fun p hp=>by
      have c:=spec (ci p hp)
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (data _ c.1).1 (data _ c.1).2.1
        (data p (si hp)).1 (data p (si hp)).2.1 c.2) mass small
  have e:ratio P=∏p∈P,((p:ℚ)+1)/p:=by
    apply prod_congr rfl
    intro p hp
    have nz:(p:ℚ)≠0:=by exact_mod_cast (data p hp).1.ne_zero
    field_simp
  rwa [e]

end FermatFixedPoolForest
#print axioms FermatFixedPoolForest.bound
