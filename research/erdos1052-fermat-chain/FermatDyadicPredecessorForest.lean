import Mathlib

/-! The forest argument of @jaredsaintaubin, merged reduction #44980
and its predecessor, with a local lower bound t c for the multiplier of
a predecessor of c. This assigns the terminal weight (1+2/t c)/(c+1). -/
namespace FermatDyadicPredecessor
open Finset

def rate (t:ℕ→ℕ) (p:ℕ) : ℚ := (1+2/(t p:ℚ))/((p:ℚ)+1)

theorem forest (P I:Finset ℕ) (sub:I⊆P) (g t:ℕ→ℕ)
    (levels:∀p,2≤t p) (members:∀p∈P,2≤p) (child:∀p∈I,g p∈P)
    (inj:Set.InjOn g I) (twice:∀p∈I,t (g p)*g p≤p+1)
    {b:ℚ} (mass:∑p∈P\I,rate t p≤b) (small:b<1) :
    (∏p∈P,((p:ℚ)+1)/p)*(1-b)≤1 := by
  let wt (p:ℕ) : ℚ := ((p:ℚ)+1)/p
  let pot (p:ℕ) : ℚ := (t p:ℚ)*p/((t p:ℚ)*p-2)
  let cap (p:ℕ) : ℚ := ((p:ℚ)+1)*t p/((t p:ℚ)*p-2)
  let charge (p:ℕ) := rate t p
  have denpos {p:ℕ} (hp:2≤p) : 0<(t p:ℚ)*p-2:=by
    have pp:(2:ℚ)≤p:=by exact_mod_cast hp
    have tp:(2:ℚ)≤t p:=by exact_mod_cast levels p
    have hmul:=mul_le_mul tp pp (by norm_num : (0:ℚ)≤2) (by linarith : (0:ℚ)≤t p)
    linarith
  have wtPot {p:ℕ} (hp:2≤p) : wt p*pot p=cap p:=by
    have dp:=denpos hp
    have pp:(2:ℚ)≤p:=by exact_mod_cast hp
    unfold wt pot cap
    field_simp [ne_of_gt dp,show (p:ℚ)≠0 by linarith]
  have supplierStep {c p:ℕ} (hc:2≤c) (hp:2≤p) (sup:t c*c≤p+1) : cap p≤pot c:=by
    have pp:(2:ℚ)≤p:=by exact_mod_cast hp
    have tp:(2:ℚ)≤t p:=by exact_mod_cast levels p
    have sr:(t c:ℚ)*c≤p+1:=by exact_mod_cast sup
    have dd:0<(p:ℚ)-1:=by linarith
    calc cap p ≤ ((p:ℚ)+1)/(p-1) := by
           apply (div_le_div_iff₀ (denpos hp) dd).mpr
           nlinarith only [mul_nonneg (sub_nonneg.mpr tp) (show 0≤(p:ℚ)+1 by linarith)]
         _ ≤ pot c := by
           apply (div_le_div_iff₀ dd (denpos hc)).mpr
           nlinarith only [sr]
  have oneLePot {p:ℕ} (hp:2≤p) : 1≤pot p := by
    apply (le_div_iff₀ (denpos hp)).mpr
    linarith
  have capNonnegative {p:ℕ} (hp:2≤p) : 0≤cap p:=div_nonneg (by positivity) (denpos hp).le
  have forestBound (P I : Finset ℕ) (sub : I⊆P) (g : ℕ→ℕ)
      (members : ∀p∈P,2≤p) (child : ∀p∈I,g p∈P) (inj : Set.InjOn g I)
      (twice : ∀p∈I,t (g p)*g p≤p+1) :
      ∏p∈P,wt p ≤ ∏p∈P\I,cap p := by
    classical
    have eq : ∏p∈P,wt p*pot p = (∏p∈P,wt p)*(∏p∈P,pot p) := Finset.prod_mul_distrib
    have subProd : ∏p∈I,pot (g p) ≤ ∏p∈P,pot p := by
      rw [←Finset.prod_image inj]
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact child p hp
      · intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact (oneLePot (members _ (child p hp))).trans' zero_le_one
      · intro p hp _
        exact oneLePot (members p hp)
    have up : ∏p∈I,cap p ≤ ∏p∈I,pot (g p) := Finset.prod_le_prod
      (fun p hp=>capNonnegative (members p (sub hp))) (fun p hp=>supplierStep (members _ (child p hp)) (members _ (sub hp)) (twice p hp))
    have tpos : 0<∏p∈P,pot p := Finset.prod_pos (fun p hp=>zero_lt_one.trans_le (oneLePot (members p hp)))
    have lpos : 0≤∏p∈P\I,cap p := Finset.prod_nonneg (fun p hp=>capNonnegative (members _ (Finset.mem_sdiff.mp hp).1))
    apply (mul_le_mul_iff_left₀ tpos).mp
    calc
      _ = ∏p∈P,cap p := by rw [←eq];exact Finset.prod_congr rfl (fun p hp=>wtPot (members p hp))
      _ = (∏p∈P\I,cap p)*(∏p∈I,cap p) := (Finset.prod_sdiff sub).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (up.trans subProd) lpos

  have complementProduct (T : Finset ℕ) (v : ℕ→ℚ)
      (nn : ∀x∈T,0≤v x) (ub : ∀x∈T,v x≤1) :
      1-∑x∈T,v x≤∏x∈T,(1-v x) := by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      have cond := ih (fun i hi=>nn i (Finset.mem_insert_of_mem hi)) (fun i hi=>ub i (Finset.mem_insert_of_mem hi))
      have u := ub x (Finset.mem_insert_self ..)
      have n := nn x (Finset.mem_insert_self ..)
      have sum := Finset.sum_nonneg (s:=T) (fun i hi=>nn i (Finset.mem_insert_of_mem hi))
      have bound := mul_le_mul_of_nonneg_left cond (sub_nonneg.mpr u)
      rw [Finset.sum_insert hx,Finset.prod_insert hx]
      nlinarith [mul_nonneg n sum]

  have leafBound (P I : Finset ℕ) (sub : I⊆P) (g : ℕ→ℕ)
      (members : ∀p∈P,2≤p) (child : ∀p∈I,g p∈P) (inj : Set.InjOn g I)
      (twice : ∀p∈I,t (g p)*g p≤p+1) {b : ℚ} (mass : ∑p∈P\I,charge p≤b) (small : b<1) :
      (∏p∈P,wt p)*(1-b)≤1 := by
    let T:=P\I
    have hin {p} (hp : p∈T) : 2≤p := members p (Finset.mem_sdiff.mp hp).1
    have low (p) (hp:p∈T) : 0≤charge p := by unfold charge rate;positivity
    have high (p) (hp:p∈T) : charge p≤1 := by
      have pp : (2:ℚ)≤p := by exact_mod_cast hin hp
      change rate t p≤1
      have tt:(2:ℚ)≤t p:=by exact_mod_cast levels p
      have ft:2/(t p:ℚ)≤1:=(div_le_one (by linarith)).mpr tt
      exact (div_le_one (by positivity : 0<(p:ℚ)+1)).mpr (by linarith)
    have inv (p) (hp:p∈T) : cap p*(1-charge p)=1 := by
      have pp : (2:ℚ)≤p := by exact_mod_cast hin hp
      have tt:(2:ℚ)≤t p:=by exact_mod_cast levels p
      have dp:=denpos (hin hp)
      unfold cap charge rate
      rw [div_mul_eq_mul_div]
      apply (div_eq_iff (ne_of_gt dp)).mpr
      field_simp [show (t p:ℚ)≠0 by linarith,show (p:ℚ)+1≠0 by linarith]
      ring
    have denom := complementProduct T charge low high
    have hleft : 1-b≤∏p∈T,(1-charge p) := by change (∑p∈T,charge p)≤b at mass;linarith
    have cp : 0≤∏p∈T,cap p := Finset.prod_nonneg (fun p hp=>capNonnegative (hin hp))
    calc
      _ ≤ (∏p∈T,cap p)*(1-b) := mul_le_mul_of_nonneg_right (forestBound P I sub g members child inj twice) (by linarith)
      _ ≤ (∏p∈T,cap p)*(∏p∈T,(1-charge p)) := mul_le_mul_of_nonneg_left hleft cp
      _ = 1 := by rw [←Finset.prod_mul_distrib];exact Finset.prod_eq_one inv

  exact leafBound P I sub g members child inj twice mass small


end FermatDyadicPredecessor
#print axioms FermatDyadicPredecessor.forest
