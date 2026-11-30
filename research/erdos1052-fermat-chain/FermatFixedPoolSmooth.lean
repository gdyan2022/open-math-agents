import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-! The two-prime smooth-leaf estimate from @jaredsaintaubin's window
argument with an arbitrary finite grid of odd parts. Each exceptional
odd part starts its dyadic series at its first permissible denominator. -/
namespace FermatFixedPoolSmooth
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052 (finiteGeom)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (smooth_recip)
theorem dyadic (T : Finset ℕ) {H d : ℕ} (pos:0<H) (big : ∀p∈T,H≤p+1)
    (shape : ∀ p ∈ T, ∃ i : ℕ, p+1=2^i*d) :
    ∑p∈T,2/((p:ℚ)+1) ≤ 4/(H:ℚ) := by
  classical
  by_cases hne : T.Nonempty
  · let index (p : ℕ) := if hp : p∈T then (shape p hp).choose else 0
    have eq (p : ℕ) (hp : p∈T) : p+1=2^(index p)*d := by
      simpa [index,hp] using (shape p hp).choose_spec
    let A := T.image index
    have an : A.Nonempty := hne.image index
    let k := A.min' an
    obtain ⟨w,hw,iw⟩ := Finset.mem_image.mp (show k ∈ A from Finset.min'_mem A an)
    let j := fun p => index p - k
    have least (p : ℕ) (hp : p∈T) : k ≤ index p :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem index hp)
    have shift (p : ℕ) (hp : p∈T) : p+1=(w+1)*2^(j p) := by
      have h := least p hp
      have split : index p = k + j p := by dsimp [j]; omega
      calc
        p+1 = 2^(index p)*d := eq p hp
        _ = (2^k*d)*2^(j p) := by
          conv_lhs => rw [split,pow_add]
          ac_rfl
        _ = (w+1)*2^(j p) := by rw [eq w hw,iw]
    have inj : Set.InjOn j T := by
      intro p hp q hq e
      have z := shift p hp
      rw [e,←shift q hq] at z
      omega
    have term (p : ℕ) (hp : p∈T) : 2/((p:ℚ)+1)=
        (2/((w:ℚ)+1))*(1/2:ℚ)^(j p) := by
      have e : (p:ℚ)+1=((w:ℚ)+1)*(2:ℚ)^(j p) := by exact_mod_cast shift p hp
      rw [e,div_pow,one_pow]
      field_simp
    have g := finiteGeom (T.image j) (by norm_num : (0:ℚ)≤1/2) (by norm_num : (1/2:ℚ)<1)
    norm_num at g
    have first : (H:ℚ)≤(w:ℚ)+1:=by exact_mod_cast big w hw
    have good:0<(H:ℚ):=by exact_mod_cast pos
    calc
      _ = (2/((w:ℚ)+1))*∑i∈T.image j,(1/2:ℚ)^i := by
        rw [Finset.sum_image inj,Finset.mul_sum]
        exact Finset.sum_congr rfl term
      _ ≤ (2/((w:ℚ)+1))*2 := mul_le_mul_of_nonneg_left g (by positivity)
      _ = 4/((w:ℚ)+1) := by ring
      _ ≤ _ := (div_le_div_iff₀ (by positivity) good).mpr (by linarith)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.sum_empty]
    positivity


def price (z y:ℕ) (grid:Finset ℕ) (cut:ℕ→ℕ) : ℚ :=
  (∑d∈grid,4/((2^(cut d)*d:ℕ):ℚ)) +
  2*((z:ℚ)/(z-1)*((y:ℚ)/(y-1))-∑d∈grid,1/(d:ℚ))

theorem pure (T grid:Finset ℕ) (cut:ℕ→ℕ) {B z y:ℕ} (zpr:z.Prime) (ypr:y.Prime) (ne:z≠y)
    (big:∀p∈T,B<p) (odd:∀p∈T,p%2=1)
    (smooth:∀p∈T,∀r:ℕ,r.Prime → r≠2 → r∣p+1 → r=z ∨ r=y)
    (gridOK:∀d∈grid,d≠0 ∧ ∀r:ℕ,r.Prime → r∣d → r∈({z,y}:Finset ℕ))
    (before:∀d∈grid,cut d=0 ∨ 2^(cut d-1)*d≤B+1) :
    (∑p∈T,2/((p:ℚ)+1))≤price z y grid cut := by
  classical
  let a (p : ℕ) := (p+1)/2
  let k (p : ℕ) := (a p).factorization 2
  let u (p : ℕ) := a p / 2^(k p)
  have half (p : ℕ) (hp : p∈T) : 2*a p = p+1 := by
    have h := odd p hp
    dsimp [a]; omega
  have posA (p : ℕ) (hp : p∈T) : 0<a p := by have h := half p hp; omega
  have form (p : ℕ) (hp : p∈T) : p+1 = 2 * 2^(k p)*u p := by
    rw [mul_assoc,Nat.ordProj_mul_ordCompl_eq_self (a p) 2,half p hp]
  have unitData (p : ℕ) (hp : p∈T) :
      u p ≠ 0 ∧ ∀r : ℕ, r.Prime → r∣u p → r∈({z,y}:Finset ℕ) := by
    refine ⟨(Nat.ordCompl_pos 2 (posA p hp).ne').ne',?_⟩
    intro r hr hd
    have r2 : r≠2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two (posA p hp).ne' hd
    have dp : r∣p+1 := (form p hp) ▸ (dvd_mul_of_dvd_right hd _)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using smooth p hp r hr r2 dp
  let U:=(T.image u)\grid
  let D:=grid∪U
  have disj:Disjoint grid U:=disjoint_left.mpr (fun _ hg hu=>(mem_sdiff.mp hu).2 hg)
  have maps (p:ℕ) (hp:p∈T) : u p∈D:=by
    by_cases e:u p∈grid
    · exact mem_union_left _ e
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_image_of_mem u hp,e⟩)
  have allowed (d:ℕ) (hd:d∈D) : d≠0 ∧ ∀r:ℕ,r.Prime → r∣d → r∈({z,y}:Finset ℕ):=by
    rcases mem_union.mp hd with hg|rest
    · exact gridOK d hg
    · obtain ⟨p,hp,rfl⟩:=mem_image.mp (mem_sdiff.mp rest).1
      exact unitData p hp
  have recips:=smooth_recip ({z,y}:Finset ℕ) (by
    intro p hp; rcases mem_insert.mp hp with e|e
    · exact e ▸ zpr
    · exact (mem_singleton.mp e) ▸ ypr) D allowed
  rw [show D=grid∪U from rfl,sum_union disj,prod_insert (by simpa using ne),prod_singleton] at recips
  let fiber (d:ℕ):=T.filter (fun p=>u p=d)
  have eqf (d p:ℕ) (hp:p∈fiber d) : p+1=2^(k p+1)*d:=by
    obtain ⟨ht,eq⟩:=mem_filter.mp hp
    rw [pow_succ',←eq]; exact form p ht
  have cutoff (d:ℕ) (hd:d∈grid) : (∑p∈fiber d,2/((p:ℚ)+1))≤4/((2^(cut d)*d:ℕ):ℚ):=by
    have dp:=Nat.pos_of_ne_zero (gridOK d hd).1
    apply dyadic (d:=d) (fiber d) (Nat.mul_pos (pow_pos (by decide) _) dp) _ (fun p hp=>⟨k p+1,eqf d p hp⟩)
    intro p hp
    have high:=big p (mem_filter.mp hp).1
    have first:cut d≤k p+1:=by
      rcases before d hd with empty|prev
      · omega
      by_contra! fail
      have lhs:=Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0<2) (show k p+1≤cut d-1 by omega))
      have now:=eqf d p hp
      omega
    rw [eqf d p hp]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) first)
  have tail (d : ℕ) (_hd : d∈U) : ∑ p ∈ fiber d, 2/((p:ℚ)+1) ≤ 2*(1/(d:ℚ)) := by
    have inj : Set.InjOn k (fiber d) := by
      intro p hp q hq eq
      have sp := form p (Finset.mem_filter.mp hp).1
      have sq := form q (Finset.mem_filter.mp hq).1
      rw [eq,(Finset.mem_filter.mp hp).2] at sp
      rw [(Finset.mem_filter.mp hq).2] at sq
      omega
    have term (p : ℕ) (hp : p∈fiber d) : 2/((p:ℚ)+1) = 1/(d:ℚ)*(1/2:ℚ)^(k p) := by
      have sp := form p (Finset.mem_filter.mp hp).1
      rw [(Finset.mem_filter.mp hp).2] at sp
      have e : (p:ℚ)+1=2*(2:ℚ)^(k p)*d := by exact_mod_cast sp
      rw [e,div_pow,one_pow]
      field_simp
    have geom := finiteGeom ((fiber d).image k) (by norm_num : (0:ℚ)≤1/2) (by norm_num : (1/2:ℚ)<1)
    norm_num at geom
    calc
      _ = 1/(d:ℚ)*∑i∈(fiber d).image k,(1/2:ℚ)^i := by
        rw [Finset.sum_image inj,Finset.mul_sum]
        exact Finset.sum_congr rfl term
      _ ≤ 1/(d:ℚ)*2 := mul_le_mul_of_nonneg_left geom (by positivity)
      _ = _ := mul_comm _ _
  have tailSum := Finset.sum_le_sum tail
  rw [←Finset.mul_sum] at tailSum
  have fine:=sum_le_sum cutoff
  rw [←Finset.sum_fiberwise_of_maps_to (g:=u) (t:=D) maps]
  change (∑d∈grid∪U,∑p∈fiber d,2/((p:ℚ)+1))≤_
  rw [sum_union disj,price]
  linarith only [recips,tailSum,fine]

end FermatFixedPoolSmooth
#print axioms FermatFixedPoolSmooth.dyadic
#print axioms FermatFixedPoolSmooth.pure
