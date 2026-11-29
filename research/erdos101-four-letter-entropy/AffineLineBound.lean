import RankArrayBound
import ParametrizedLines

/-! The geometric encoding and the affine support arguments are adapted from
@CataP97, four-value coordinate manuscript, commit
c4bec234ae466d1078e308b6aa6dafcbe1610183 (FourSymbols.lean,
AffineAlphabet.lean, ParametrizedLines.lean). In particular, the monotonicity
of coordinate ranks, the orientation by endpoint code, and line uniqueness
through two marked points are due to that work. The counting step includes
the constant tuples and uses the six-row entropy inequality. -/

namespace E101Geometric
open scoped Classical
open Erdos101FourAlphabet

private theorem unoriented_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → Fin 4)) (T : Finset (Fin 4 → ι → Fin 4))
    (rank : (ι → Fin 4) → ℕ)
    (good : ∀ w∈T, ∀ i, WordValid (fun j => w j i))
    (ordered : ∀ w∈T, rank (w 0) < rank (w 3))
    (mem : ∀ w∈T, ∀ j, w j∈S) :
    ((2*T.card + S.card : ℕ) : ℝ) ≤ (S.card : ℝ)^((108:ℝ)/73) := by
  classical
  let U := T ∪ T.image turn
  have sep : Disjoint T (T.image turn) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    have a := ordered _ hx
    have b := ordered _ hw
    have rev0 : (0 : Fin 4).rev = 3 := by decide
    have rev3 : (3 : Fin 4).rev = 0 := by decide
    simp only [turn,rev0,rev3] at a
    exact (not_lt_of_ge b.le) a
  have size : U.card = 2*T.card := by
    rw [Finset.card_union_of_disjoint sep,Finset.card_image_of_injective _ turn_involutive.injective]
    omega
  have allGood (w : Fin 4 → ι → Fin 4) (hw : w∈U) (i : ι) :
      WordValid (fun j => w j i) := by
    rcases Finset.mem_union.mp hw with h|h
    · exact good w h i
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact valid_turn (good v hv i)
  have active (w : Fin 4 → ι → Fin 4) (hw : w∈U) : w 0 ≠ w 3 := by
    rcases Finset.mem_union.mp hw with h|h
    · exact fun e => (lt_irrefl (rank (w 3))) (e ▸ ordered w h)
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      have rev0 : (0 : Fin 4).rev = 3 := by decide
      have rev3 : (3 : Fin 4).rev = 0 := by decide
      simp only [turn,rev0,rev3]
      exact fun e => (lt_irrefl (rank (v 0))) (e ▸ ordered v hv)
  have allMem (w : Fin 4 → ι → Fin 4) (hw : w∈U) (j : Fin 4) : w j∈S := by
    rcases Finset.mem_union.mp hw with h|h
    · exact mem w h j
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact mem v hv j.rev

  let diagonal (p : ι → Fin 4) := fun _ : Fin 4 => p
  have dinj : Function.Injective diagonal := fun _ _ eq => congrFun eq 0
  have disj : Disjoint U (S.image diagonal) := by
    apply Finset.disjoint_left.mpr
    intro w hw dw
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp dw
    exact active _ hw rfl
  have population : (U ∪ S.image diagonal).card = 2*T.card + S.card := by
    rw [Finset.card_union_of_disjoint disj, size, Finset.card_image_of_injective _ dinj]
  let e := (Fintype.equivFin ι).symm
  let reindex (p : ι → Fin 4) := fun k => p (e k)
  have ri : Function.Injective reindex := by
    intro p q eq
    funext i
    obtain ⟨k,rfl⟩ := e.surjective i
    exact congrFun eq k
  let recode (V : Fin 4 → ι → Fin 4) := fun j => reindex (V j)
  have vi : Function.Injective recode := by
    intro v w eq
    funext j
    exact ri (congrFun eq j)
  have modes (f : Fin 4 → Fin 4) (hf : WordValid f) :
      ∃ r : Fin 6, ∀ j, f j = E101RankRows.letter j r := by
    have const_mode : ∀ v : Fin 4, ∃ r : Fin 6, ∀ j, v = E101RankRows.letter j r := by decide
    rcases hf with h|h|h
    · obtain ⟨r,hr⟩ := const_mode (f 0)
      exact ⟨r,fun j => (h j).trans (hr j)⟩
    · subst f
      exact ⟨4,by decide⟩
    · subst f
      exact ⟨5,by decide⟩
  have into : (U ∪ S.image diagonal).image recode ⊆
      E101Words.tuples (fun _ => S.image reindex) := by
    intro v hv
    obtain ⟨W,hw,rfl⟩ := Finset.mem_image.mp hv
    apply E101Words.mem_tuples.mpr
    rcases Finset.mem_union.mp hw with u|diag
    · exact ⟨fun j => Finset.mem_image_of_mem _ (allMem W u j),
        fun i => modes _ (allGood W u (e i))⟩
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp diag
      exact ⟨fun _ => Finset.mem_image_of_mem _ hp,
        fun i => modes _ (Or.inl fun _ => rfl)⟩
  have hc := Finset.card_le_card into
  rw [Finset.card_image_of_injective _ vi,population] at hc
  have result := E101Words.same_tuples (S.image reindex)
  rw [Finset.card_image_of_injective _ ri] at result
  exact (Nat.cast_le.mpr hc).trans result

private lemma turn_range {α : Type*} [DecidableEq α] (f : Fin 4 → α) :
    Finset.univ.image (fun j : Fin 4 => f j.rev) = Finset.univ.image f := by
  ext x
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j.rev)
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨j.rev,Finset.mem_univ _,by simp⟩

/-- A family of four-point line supports in a four-alphabet product has at
most half of the excess of the 108/73 power over the point count. -/
theorem support_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → ℝ)) (T : Finset (Finset (ι → ℝ)))
    (cap : ∀ i, (S.image (fun x => x i)).card ≤ 4)
    (sub : ∀ Q∈T, Q⊆S) (aff : ∀ Q∈T, AffineFour Q) :
    ((2*T.card + S.card : ℕ) : ℝ) ≤ (S.card : ℝ)^((108:ℝ)/73) := by
  classical
  let A (i : ι) := S.image (fun x => x i)
  let ρ (x : ι → ℝ) (i : ι) := rankValue (A i) (cap i) (x i)
  let code (w : ι → Fin 4) := (Fintype.equivFin (ι → Fin 4) w).val
  have rhoInj : Set.InjOn ρ ↑S := by
    intro x hx y hy eq
    funext i
    exact rankValue_injOn (cap i) (Finset.mem_image_of_mem _ hx)
      (Finset.mem_image_of_mem _ hy) (congrFun eq i)
  have codeInj : Function.Injective code := fun _ _ e =>
    (Fintype.equivFin (ι → Fin 4)).injective (Fin.ext e)
  have witness (K : {Q // Q∈T}) : ∃ V : Fin 4 → ι → Fin 4,
      (∀ i, WordValid (fun j => V j i)) ∧ code (V 0) < code (V 3) ∧
      (∀ j, V j ∈ S.image ρ) ∧ Finset.univ.image V = K.val.image ρ := by
    obtain ⟨x,v,vn,time,mono,form⟩ := aff K.val K.property
    let orig (j : Fin 4) (i : ι) := x i + time j * v i
    let W (j : Fin 4) := ρ (orig j)
    have inK (j : Fin 4) : orig j∈K.val := (form _).mpr ⟨j,rfl⟩
    have inS (j : Fin 4) : orig j∈S := sub K.val K.property (inK j)
    have ww (i : ι) : WordValid (fun j => W j i) :=
      affine_coordinate_word (cap i) (x i) (v i) mono
        (fun j => Finset.mem_image_of_mem _ (inS j))
    have important : W 0 ≠ W 3 := by
      intro equal
      have eo := rhoInj (inS 0) (inS 3) equal
      obtain ⟨i,vi⟩ : ∃ i, v i ≠ 0 := by
        by_contra! no
        exact vn (funext no)
      have coord := congrFun eo i
      have tt : time 0 < time 3 := mono (by decide)
      have constraint : (time 0-time 3)*v i=0 := by
        dsimp only [orig] at coord
        linear_combination coord
      exact (mul_ne_zero (sub_ne_zero.mpr tt.ne) vi) constraint
    have wMem (j : Fin 4) : W j∈ S.image ρ := Finset.mem_image_of_mem _ (inS j)
    have range : Finset.univ.image W = K.val.image ρ := by
      ext y
      constructor
      · intro hy
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_image.mpr ⟨orig j,inK j,rfl⟩
      · intro hy
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨j,hj⟩ := (form p).mp hp
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,congrArg ρ hj⟩
    rcases lt_or_gt_of_ne (fun e => important (codeInj e)) with forward|backward
    · exact ⟨W,ww,forward,wMem,range⟩
    refine ⟨turn W,fun i => valid_turn (ww i),?_,fun j => wMem j.rev,?_⟩
    · have rev0 : (0:Fin 4).rev=3 := by decide
      have rev3 : (3:Fin 4).rev=0 := by decide
      simpa only [turn,rev0,rev3] using backward
    · exact (turn_range W).trans range
  choose V words orientation mem ranges using witness
  let Q := T.attach.image V
  have unique : Function.Injective V := by
    intro a b same
    have im : a.val.image ρ = b.val.image ρ := by rw [← ranges a,← ranges b,same]
    apply Subtype.ext
    ext z
    constructor
    · intro zm
      have img := Finset.mem_image_of_mem ρ zm
      rw [im] at img
      obtain ⟨y,ym,eq⟩ := Finset.mem_image.mp img
      have same := rhoInj (sub b.val b.property ym) (sub a.val a.property zm) eq
      exact same ▸ ym
    · intro zm
      have img := Finset.mem_image_of_mem ρ zm
      rw [←im] at img
      obtain ⟨y,ym,eq⟩ := Finset.mem_image.mp img
      have same := rhoInj (sub a.val a.property ym) (sub b.val b.property zm) eq
      exact same ▸ ym
  have Qcard : Q.card = T.card := by rw [Finset.card_image_of_injective _ unique,Finset.card_attach]
  have Scard : (S.image ρ).card = S.card := Finset.card_image_of_injOn rhoInj
  have all (w : Fin 4 → ι → Fin 4) (hw : w∈Q) :
      (∀ i, WordValid (fun j => w j i)) ∧ code (w 0)<code (w 3) ∧ ∀ j, w j∈S.image ρ := by
    obtain ⟨K,_,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨words K,orientation K,mem K⟩
  have bound := unoriented_count (S.image ρ) Q code
    (fun w hw => (all w hw).1) (fun w hw => (all w hw).2.1) (fun w hw => (all w hw).2.2)
  rwa [Qcard,Scard] at bound

private lemma active_coordinate {ι : Type*} {v : ι → ℝ} (hv : v ≠ 0) : ∃ i, v i≠0 := by
  by_contra! h
  exact hv (funext h)

private lemma recover_time {ι : Type*} (a v : ι → ℝ) {i : ι} (hv : v i≠0) (t : ℝ) :
    (pointAt a v t i-a i)/v i=t := by
  change (a i+t*v i-a i)/v i=t
  rw [show a i+t*v i-a i=t*v i by ring,mul_div_cancel_right₀ _ hv]

private lemma present_four {ι : Type*} (Q : Finset (ι → ℝ)) (four : Q.card=4)
    (a v : ι → ℝ) (hv : v≠0) (sub : ∀ p∈Q, p∈Set.range (pointAt a v)) :
    AffineFour Q := by
  classical
  obtain ⟨i,vi⟩ := active_coordinate hv
  let time (p : ι → ℝ) : ℝ := (p i-a i)/v i
  have recover (p : ι → ℝ) (hp : p∈Q) : pointAt a v (time p)=p := by
    obtain ⟨t,rfl⟩ := sub p hp
    change pointAt a v ((pointAt a v t i-a i)/v i)=pointAt a v t
    rw [recover_time _ _ vi]
  have inj : Set.InjOn time ↑Q := by
    intro p hp q hq eq
    calc
      p = pointAt a v (time p) := (recover p hp).symm
      _ = q := by rw [eq,recover q hq]
  let values := Q.image time
  have card : values.card=4 := (Finset.card_image_of_injOn inj).trans four
  let sorted := values.orderEmbOfFin card
  refine ⟨a,v,hv,sorted,sorted.strictMono,?_⟩
  intro x
  constructor
  · intro hx
    have h : time x∈values := Finset.mem_image_of_mem _ hx
    have ht : time x∈Set.range sorted := by
      rw [Finset.range_orderEmbOfFin]
      exact h
    obtain ⟨j,eq⟩ := ht
    refine ⟨j,?_⟩
    change pointAt a v (sorted j)=x
    rw [eq,recover x hx]
  · intro hx
    obtain ⟨j,rfl⟩ := hx
    obtain ⟨p,pm,eq⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem values card j)
    change pointAt a v (sorted j) ∈ Q
    change time p = sorted j at eq
    rwa [←eq,recover p pm]

/-- If each coordinate assumes at most four values on S, every finite family
of distinct affine lines containing four marks has cardinality at most
half of the excess of the 108/73 power over the point count. -/
theorem affine_lines {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset (ι → ℝ)) (T : Finset (Set (ι → ℝ)))
    (cap : ∀ i, (S.image (fun x => x i)).card≤4)
    (lines : ∀ L∈T, ∃ a v : ι → ℝ, v≠0 ∧ L=Set.range (pointAt a v))
    (rich : ∀ L∈T, 4≤(S.filter (fun p => p∈L)).card) :
    ((2*T.card + S.card : ℕ) : ℝ) ≤ (S.card : ℝ)^((108:ℝ)/73) := by
  classical
  let trace (L : Set (ι → ℝ)) := S.filter (fun p => p∈L)
  let Q := T.image trace
  have inj : Set.InjOn trace ↑T := by
    intro L lm M mm same
    obtain ⟨a,v,_,hL⟩ := lines L lm
    obtain ⟨b,w,_,hM⟩ := lines M mm
    obtain ⟨p,q,hp,hq,ne⟩ := Finset.one_lt_card_iff.mp ((by decide : 1<4).trans_le (rich L lm))
    have pL : p∈L := (Finset.mem_filter.mp hp).2
    have qL : q∈L := (Finset.mem_filter.mp hq).2
    have pl : p∈trace L := hp
    have ql : q∈trace L := hq
    have pm : p∈trace M := same ▸ pl
    have qm : q∈trace M := same ▸ ql
    have pM : p∈M := (Finset.mem_filter.mp pm).2
    have qM : q∈M := (Finset.mem_filter.mp qm).2
    rw [hL] at pL qL
    rw [hM] at pM qM
    exact hL.trans ((range_from_pair pL qL ne).trans (range_from_pair pM qM ne).symm) |>.trans hM.symm
  have card : Q.card=T.card := Finset.card_image_of_injOn inj
  have sub : ∀ K∈Q, K⊆S := by
    intro K hk
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.filter_subset _ _
  have affine : ∀ K∈Q, AffineFour K := by
    intro K hk
    obtain ⟨L,HL,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨a,v,hv,eq⟩ := lines L HL
    have h := rich L HL
    have up : (trace L).card≤4 := by
      dsimp only [trace]
      rw [eq]
      exact four_alphabet_slice_bound S cap a v hv
    apply present_four (trace L) (le_antisymm up h) a v hv
    intro p hp
    exact eq ▸ (Finset.mem_filter.mp hp).2
  rw [←card]
  exact support_bound S Q cap sub affine

end E101Geometric

#print axioms E101Geometric.affine_lines
