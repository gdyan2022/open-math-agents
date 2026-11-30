import BinaryFixedPoolUniform

/-! Finite certificates for divisibility requirements, incompatible ordinary
suppliers, and exact upper and lower abundance tests on a partial choice. -/
namespace FermatFixedBox
open Finset FermatFixedPoolActual FermatFixedPoolForest
def front : Finset ℕ := {223,7933,19423}

structure Laws (X L : Finset ℕ) : Prop where
  need : ∀p∈X,∀r∈L,r.Prime → r≠2 → r∣p+1 → r∈X
  clash : ∀p∈X,∀q∈X,∀r∈front∪X,r∣p+1 → r∣q+1 → p=q

def linked (p : ℕ) (S : Finset ℕ) : Prop :=
  ∀r∈S,r=p ∨ ∃q∈S,r<q ∧ r∣q+1
instance (p : ℕ) (S : Finset ℕ) : Decidable (linked p S) := by unfold linked; infer_instance

theorem force {X L : Finset ℕ} (law : Laws X L) {p : ℕ} {S : Finset ℕ}
    (link : linked p S) (ok : ∀r∈S, r≠p → r∈L ∧ r.Prime ∧ r≠2) (hp : p∈X) : S⊆X := by
  classical
  let M := S.sup id
  have aux (k : ℕ) : ∀r∈S, M-r=k → r∈X := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro r hr eq
      by_cases same : r=p
      · exact same ▸ hp
      rcases link r hr with e|⟨q,hq,lt,dv⟩
      · exact e ▸ hp
      · have cap : q≤M := Finset.le_sup (f:=id) hq
        have inc : M-q<k := by omega
        obtain ⟨mem,pr,two⟩:=ok r hr same
        exact law.need q (ih _ inc q hq rfl) r mem pr two dv
  exact fun r hr=>aux _ r hr rfl

structure Witness where
  q : ℕ
  a : ℕ
  b : ℕ
  r : ℕ
  deriving DecidableEq, Repr

def conflict (support : ℕ→Finset ℕ) (p : ℕ) (w : Witness) : Prop :=
  w.a∈support p ∧ w.b∈support w.q ∧ w.a≠w.b ∧
  (w.r∈front ∨ w.r∈support p) ∧ w.r∣w.a+1 ∧ w.r∣w.b+1
instance (support : ℕ→Finset ℕ) (p : ℕ) (w : Witness) : Decidable (conflict support p w) := by unfold conflict; infer_instance

theorem incompatible {X L : Finset ℕ} (law : Laws X L) {s : ℕ→Finset ℕ}
    (forces : ∀p∈X,s p⊆X) {p : ℕ} {w : Witness} (hit : conflict s p w) (hp : p∈X) : w.q∉X := by
  intro hq
  obtain ⟨a,b,ab,r,u,v⟩:=hit
  exact ab (law.clash _ (forces _ hp a) _ (forces _ hq b) _
    (r.elim (fun t=>mem_union_left _ t) (fun t=>mem_union_right _ (forces _ hp t))) u v)

structure Bounds (X Y P : Finset ℕ) : Prop where
  lower : Y⊆X
  upper : X⊆P

theorem admitChoice {X Y P Y' P' A E : Finset ℕ} (old : Bounds X Y P)
    (haveA : A⊆X) (missE : ∀q∈E,q∉X) (lo : Y'⊆Y∪A) (hi : P\P'⊆E) : Bounds X Y' P' := by
  refine ⟨fun _ m=>(mem_union.mp (lo m)).elim (fun t=>old.lower t) (fun t=>haveA t),?_⟩
  intro q hq
  by_contra bad
  exact missE _ (hi (mem_sdiff.mpr ⟨old.upper hq,bad⟩)) hq

theorem exclude {X Y P P' : Finset ℕ} (old : Bounds X Y P)
    {s : ℕ→Finset ℕ} (forces : ∀q∈X,s q⊆X) {p : ℕ} (miss : p∉X)
    (cut : ∀q∈P\P',p∈s q) : Bounds X Y P' := by
  refine ⟨old.lower,?_⟩
  intro q hq
  by_contra bad
  exact miss (forces _ hq (cut _ (mem_sdiff.mpr ⟨old.upper hq,bad⟩)))

theorem monotone {A D : Finset ℕ} (ss : A⊆D) : ratio A ≤ ratio D := by
  unfold ratio
  have ge (p : ℕ) : (1:ℚ)≤1+1/(p:ℚ) := le_add_of_nonneg_right (div_nonneg zero_le_one (Nat.cast_nonneg p))
  exact Finset.prod_le_prod_of_subset_of_one_le ss (fun p _=>zero_le_one.trans (ge p)) (fun p _ _=>ge p)

def slots (Y P : Finset ℕ) := ((front∪P).filter (fun r=>∀q∈Y,¬r∣q+1)).card
theorem slots_valid {X Y P : Finset ℕ} (h : Bounds X Y P) : (available X).card ≤ slots Y P := by
  apply card_le_card
  intro r hr
  obtain ⟨u,abs⟩:=mem_filter.mp hr
  exact mem_filter.mpr ⟨(mem_union.mp u).elim (fun z=>mem_union_left _ z) (fun z=>mem_union_right _ (h.upper z)),
    fun q hq=>abs q (h.lower hq)⟩

theorem upper_fail {X Y P : Finset ℕ} (h : Bounds X Y P) (cap : ratio X≤target)
    (gt : target<ratio Y) : False := (not_lt_of_ge (monotone h.lower |>.trans cap)) gt

theorem lower_fail {X Y P : Finset ℕ} (h : Bounds X Y P) {B : ℕ} {C M : ℚ}
    (cap : target*(1-budget B (available X).card C)≤M*ratio X) (pos : 0≤M)
    (gap : M*ratio P<target*(1-budget B (slots Y P) C)) : False := by
  have n : ((available X).card:ℚ) ≤ (slots Y P:ℕ) := by exact_mod_cast slots_valid h
  have v : budget B (available X).card C ≤ budget B (slots Y P) C :=
    add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left n (by norm_num : (0:ℚ)≤2)) (add_nonneg (Nat.cast_nonneg B) zero_le_one)) (le_refl _)
  have lo:target*(1-budget B (slots Y P) C)≤M*ratio P :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left v 1) (by norm_num [target])).trans (cap.trans (mul_le_mul_of_nonneg_left (monotone h.upper) pos))
  exact (not_lt_of_ge lo) gap

theorem forbidList {X L : Finset ℕ} (law : Laws X L) {s : ℕ→Finset ℕ}
    (forces : ∀p∈X,s p⊆X) {p : ℕ} (hp : p∈X) (ws : List Witness)
    (all : ∀w∈ws,conflict s p w) : ∀q∈(ws.map Witness.q).toFinset,q∉X := by
  intro q hq
  obtain ⟨w,mem,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hq)
  exact incompatible law forces (all w mem) hp

theorem initial {X L P : Finset ℕ} (law : Laws X L) {s : ℕ→Finset ℕ} (sub : X⊆L)
    (forces : ∀p∈X,s p⊆X) (ws : List Witness) (all : ∀w∈ws,conflict s w.q w)
    (cover : L\P⊆(ws.map Witness.q).toFinset) : Bounds X ∅ P := by
  refine ⟨empty_subset _,?_⟩
  intro p hp
  by_contra no
  obtain ⟨w,mem,eq⟩:=List.mem_map.mp (List.mem_toFinset.mp (cover (mem_sdiff.mpr ⟨sub hp,no⟩)))
  have hq : w.q∈X := eq ▸ hp
  exact incompatible law forces (all w mem) hq hq

end FermatFixedBox
#print axioms FermatFixedBox.force
#print axioms FermatFixedBox.lower_fail
