import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Reuse the disjoint smooth quotients argument of the merged reduction
44980 with the Euler product of the particular list of forty-three
ordinary options. This yields one tail constant for the full partner window. -/
namespace FermatSharpDyadic
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (smooth_recip)

theorem without {c : ℚ} (T A : Finset ℕ) {y : ℕ} (yp : y.Prime) (y2 : y≠2)
    (apr : ∀r∈A, r.Prime)
    (res : ∀p∈T,p%3=1) (odd : ∀p∈T,p%2=1) (hit : ∀p∈T,y∣p+1)
    (allowed : ∀p∈T,∀r : ℕ,r.Prime → r∣p+1 → r∈insert 2 (insert 223 A))
    (euler : (∏r∈insert 2 (insert 223 A),(r:ℚ)/(r-1)) ≤ 2047/1024 + 3/2*c)
    (missing : ∀p∈T,∀m∈([1,2,4,8,16,32,64,128,256,512,1024,2048]:List ℕ),p+1≠m*y) :
    (∑p∈T,2/((p:ℚ)+1)) ≤ c*(1/(y:ℚ)) := by
  classical
  let u (p : ℕ) := (p+1)/(2*y)
  have eq (p : ℕ) (hp : p∈T) : (2*y)*u p=p+1 := by
    apply Nat.mul_div_cancel'
    have cp := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun d => y2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two yp).mp d).symm)
    exact cp.mul_dvd_of_dvd_of_dvd (by have := odd p hp; omega) (hit p hp)
  have inj : Set.InjOn u T := by
    intro p hp q hq e
    have h := congrArg (fun t => (2*y)*t) e
    simpa only [eq p hp,eq q hq,Nat.add_right_cancel_iff] using h
  have pr {r : ℕ} (hr : r∈insert 2 (insert 223 A)) : r.Prime := by
    rcases Finset.mem_insert.mp hr with rfl|h
    · exact Nat.prime_two
    rcases Finset.mem_insert.mp h with rfl|h
    · norm_num
    exact apr r h
  have smooth (v : ℕ) (hv : v∈T.image u) : v≠0 ∧
      ∀r : ℕ,r.Prime → r∣v → r∈insert 2 (insert 223 A) := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    have e := eq p hp
    refine ⟨?_,fun r rp d => allowed p hp r rp (e ▸ dvd_mul_of_dvd_right d _)⟩
    intro h
    rw [h,mul_zero] at e
    omega
  let U := T.image u
  let V := U.image (2*·)
  have disj : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro t hu hv
    obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp hu
    obtain ⟨w,hw,e⟩ := Finset.mem_image.mp hv
    obtain ⟨q,hq,eq'⟩ := Finset.mem_image.mp hw
    have h : p+1=2*(q+1) := by
      rw [←eq p hp,←eq q hq,ep,←e,←eq']
      ring
    have rp := res p hp
    have rq := res q hq
    omega
  have uv (v : ℕ) (h : v∈U∪V) : v≠0 ∧ ∀r : ℕ,r.Prime → r∣v → r∈insert 2 (insert 223 A) := by
    rcases Finset.mem_union.mp h with h|h
    · exact smooth v h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    have sw := smooth w hw
    refine ⟨Nat.mul_ne_zero (by decide) sw.1,?_⟩
    intro r hp d
    rcases hp.dvd_mul.mp d with d|d
    · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d))
    · exact sw.2 r hp d
  have total : (∑w∈U∪V,1/(w:ℚ)) = (3/2)*(∑w∈U,1/(w:ℚ)) := by
    have vinj : Set.InjOn (fun w : ℕ => 2*w) U := by
      intro a ha b hb e
      change 2*a=2*b at e
      omega
    have vs : (∑w∈V,1/(w:ℚ)) = (1/2)*(∑w∈U,1/(w:ℚ)) := by
      dsimp only [V]
      rw [Finset.sum_image vinj,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      push_cast
      ring
    rw [Finset.sum_union disj,vs]
    ring
  have sumBound : (∑w∈U,1/(w:ℚ)) ≤ c := by
    let M : List ℕ := [1,2,4,8,16,32,64,128,256,512,1024,2048]
    let ds : List ℕ := [1,2,4,8,16,32,64,128,256,512,1024]
    let C := ds.toFinset
    have disjC : Disjoint C (U∪V) := by
      apply Finset.disjoint_left.mpr
      intro v hc hv
      have hd : v∈ds := List.mem_toFinset.mp hc
      rcases Finset.mem_union.mp hv with h|h
      · obtain ⟨p,hp,e⟩ := Finset.mem_image.mp h
        have inM := (show ∀d∈ds,2*d∈M by decide) v hd
        apply missing p hp _ inM
        rw [←eq p hp,e]
        ring
      · obtain ⟨w,hw,e⟩ := Finset.mem_image.mp h
        obtain ⟨p,hp,d⟩ := Finset.mem_image.mp hw
        apply missing p hp _ ((show ∀d∈ds,d∈M by decide) v hd)
        rw [←eq p hp,d,←e]
        ring
    have cv (v : ℕ) (h : v∈C) : v≠0 ∧ ∀r : ℕ,r.Prime → r∣v → r∈insert 2 (insert 223 A) := by
      have power := (show ∀d∈ds, ∃k∈List.range 11,d=2^k by decide) v (List.mem_toFinset.mp h)
      obtain ⟨k,_,rfl⟩ := power
      refine ⟨pow_ne_zero _ (by decide),?_⟩
      intro t ht d
      exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp (ht.dvd_of_dvd_pow d)))
    have allData (v : ℕ) (hv : v∈C∪(U∪V)) : v≠0 ∧ ∀r : ℕ,r.Prime → r∣v → r∈insert 2 (insert 223 A) := by
      rcases Finset.mem_union.mp hv with h|h
      · exact cv v h
      · exact uv v h
    have bound := (smooth_recip (insert 2 (insert 223 A)) (fun _ h=>pr h) _ allData).trans euler
    have value : (∑v∈C,1/(v:ℚ))=2047/1024 := by
      change (∑v∈({1,2,4,8,16,32,64,128,256,512,1024}:Finset ℕ),1/(v:ℚ))=_
      norm_num [Finset.sum_insert]
    rw [Finset.sum_union disjC,value,total] at bound
    linarith only [bound]
  have term (p : ℕ) (hp : p∈T) : 2/((p:ℚ)+1)=1/(y:ℚ)*(1/(u p:ℚ)) := by
    have eql : 2*(y:ℚ)*(u p:ℚ)=(p:ℚ)+1 := by exact_mod_cast eq p hp
    rw [←eql]; ring
  have equal : (∑p∈T,2/((p:ℚ)+1))=(∑w∈U,1/(w:ℚ))*(1/(y:ℚ)) := by
    rw [mul_comm]
    change _=(1/(y:ℚ))*(∑v∈T.image u,1/(v:ℚ))
    rw [Finset.sum_image inj,Finset.mul_sum]
    exact Finset.sum_congr rfl term
  rw [equal]
  exact mul_le_mul_of_nonneg_right sumBound (by positivity)

def options : List ℕ := [63463,131071,155383,262147,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351,116916223,116917561,277205023,536866807,554410111,636452863,1073733343,1073758207,1108813087,2079620083,2147477503,2147483647,3741361951,4295032831,4930645087,5091590143,7482616927,7482723967,15454180087,16110701317,16636960663,17180131327,28983805951,33273350167,34360131583,34360786951,39444906847,59860992511,61816720351]
def names (y : ℕ) : Finset ℕ := ([7933,19423,65537,y]++options).toFinset
private def fixed : Finset ℕ := ([2,223,7933,19423,65537]++options).toFinset
private def term (r : ℕ) : ℚ := (r:ℚ)/(r-1)

private theorem term_bound {r : ℕ} (lo : 2 ≤ r) : 1 ≤ term r := by
  have big : (2:ℚ) ≤ r := by exact_mod_cast lo
  apply (le_div_iff₀ (by linarith : 0 < (r:ℚ)-1)).mpr
  linarith

private theorem fixed_bound :
    (40423/40422:ℚ)*(∏r∈fixed,term r) ≤ 2047/1024+3/2*(7/1000) := by decide +kernel

theorem product {y : ℕ} (yl : 40423 ≤ y) {A : Finset ℕ} (sub : A⊆names y) :
    (∏r∈insert 2 (insert 223 A),(r:ℚ)/(r-1)) ≤ 2047/1024 + 3/2*(7/1000) := by
  have grow : insert 2 (insert 223 A) ⊆ insert y fixed := by
    intro r hr
    simp only [mem_insert] at hr ⊢
    rcases hr with rfl|rfl|hr
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    have hmem := List.mem_toFinset.mp (sub hr)
    rcases List.mem_append.mp hmem with hf|ho
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with rfl|rfl|rfl|rfl <;> first | exact Or.inr (by decide) | exact Or.inl rfl
    · exact Or.inr (List.mem_toFinset.mpr (List.mem_append_right _ ho))
  have fl : ∀r∈fixed, 2 ≤ r := by decide +kernel
  have ge (r : ℕ) (mr : r∈insert y fixed) : 1 ≤ term r := by
    rcases mem_insert.mp mr with rfl|fm
    · exact term_bound (by omega)
    · exact term_bound (fl _ fm)
  have mono := Finset.prod_le_prod_of_subset_of_one_le (f:=term) grow (fun r hr=>(by decide : (0:ℚ)≤1).trans (ge r (grow hr))) (fun r hr _=>ge r hr)
  have pos : 0 ≤ ∏r∈fixed, term r :=
    Finset.prod_nonneg (fun r hr=>(by decide : (0:ℚ)≤1).trans (term_bound (fl _ hr)))
  have ins : (∏r∈insert y fixed,term r) ≤ term y*(∏r∈fixed,term r) := by
    by_cases mem : y∈fixed
    · rw [insert_eq_of_mem mem]
      exact le_mul_of_one_le_left pos (term_bound (by omega))
    · rw [Finset.prod_insert mem]
  have cap : term y ≤ (40423/40422:ℚ) := by
    have big : (40423:ℚ) ≤ y := by exact_mod_cast yl
    apply (div_le_iff₀ (by linarith : 0 < (y:ℚ)-1)).mpr
    linarith
  exact mono.trans (ins.trans ((mul_le_mul_of_nonneg_right cap pos).trans fixed_bound))

end FermatSharpDyadic
#print axioms FermatSharpDyadic.without
#print axioms FermatSharpDyadic.product
