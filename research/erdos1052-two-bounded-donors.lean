import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2

/-! Disjoint donations to the repeated prime from the two source factors for indices 3 modulo 8.
The source reachability and factorization lemmas adapt @VestigeClub's EvenLayer binary-component
construction for the exponent-20 branch. Aurifeuillean splitting and the prime-size bound are
from @vidinsky's PR #45613. -/
namespace OMA.Erdos1052AurifeuilleanDonors
open Nat Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq prime_dvd_prime_pow prod_primeFactors_pow_self)
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

theorem component_primes {P T : Finset ℕ} {C S z : ℕ} (hCS : C ∣ S)
    (hTP : T ⊆ P)
    (rootMem : ∀ q, q.Prime → q ≠ 2 → q ≠ z → q ∣ S → q ∈ P)
    (childMem : ∀ q, q.Prime → q ≠ 2 → q ≠ z → ∀ r ∈ P, q ∣ r+1 → q ∈ P)
    (roots : ∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C))
    (edge : ∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T))
    (incoming : ∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1)
    {q : ℕ} (pr : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ z) :
    q ∣ C * ∏ r ∈ T, (r+1) ↔ q ∈ T := by
  constructor
  · intro hd
    rcases pr.dvd_mul.mp hd with hc | hp
    · have hs := hc.trans hCS
      exact (roots q (rootMem q pr h2 h3 hs) hs).mpr hc
    · obtain ⟨r,hr,hrd⟩ := (pr.prime.dvd_finsetProd_iff _).mp hp
      exact (edge q (childMem q pr h2 h3 r (hTP hr) hrd) r (hTP hr) hrd).mpr hr
  · intro h
    rcases incoming q h with hc | ⟨r,hr,hrd⟩
    · exact hc.mul_right _
    · exact (hrd.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _

theorem factor_zero {X z : ℕ} {T : Finset ℕ} (nz : X≠0) (no3 : ¬z∣X)
    (entries : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠z)
    (support : ∀ q, q.Prime → q≠2 → q≠z → (q∣X ↔ q∈T))
    (simple : ∀ q∈T, ¬q^2∣X) : X=2^(X.factorization 2)*∏ q∈T,q := by
  classical
  have sub : X.primeFactors ⊆ insert 2 T := by
    intro p hp
    obtain ⟨pr,div,_⟩ := Nat.mem_primeFactors.mp hp
    by_cases eq : p=2
    · simp [eq]
    · exact mem_insert_of_mem ((support p pr eq (fun e => no3 (e ▸ div))).mp div)
  have ext := Finset.prod_subset (f:=fun p : ℕ => p^X.factorization p) sub (by
    intro p hp absent
    have pr : p.Prime := by
      rcases mem_insert.mp hp with h | h
      · simpa [h] using Nat.prime_two
      · exact (entries _ h).1
    have nd : ¬p∣X := fun hd => absent (Nat.mem_primeFactors.mpr ⟨pr,hd,nz⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd nd,pow_zero])
  have small (p : ℕ) (hp : p∈T) : X.factorization p=1 := by
    obtain ⟨pr,n2,n3⟩ := entries _ hp
    have hpos := pr.factorization_pos_of_dvd nz ((support p pr n2 n3).mpr hp)
    have lim : ¬2≤X.factorization p := fun hl => simple p hp ((pr.pow_dvd_iff_le_factorization nz).mpr hl)
    omega
  have no2 : 2∉T := fun h => (entries 2 h).2.1 rfl
  have core : (∏ q∈T,q^X.factorization q)=∏ q∈T,q :=
    prod_congr rfl fun q hq => by rw [small q hq,pow_one]
  rw [prod_primeFactors_pow_self nz,prod_insert no2,core] at ext
  exact ext

theorem source_component {a e z C : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠z) (hz : z.Prime)
    (E : (2^a+1)*(1+z^e)*(∏ p∈P,(p+1))=2^(a+1)*z^e*(∏ p∈P,p))
    (cs : C∣2^a+1) (cz : ¬z∣C) :
    ∃ T : Finset ℕ, T⊆P ∧
      (∀ q∈P, q∣2^a+1 → (q∈T ↔ q∣C)) ∧
      (∀ q∈P, ∀ r∈P, q∣r+1 → (q∈T ↔ r∈T)) ∧
      (∀ p∈T, p∣C ∨ ∃ r∈T, p∣r+1) ∧
      ((∀ p∈T, ¬z∣p+1) → ∃ k, C*(∏ p∈T,(p+1))=2^k*(∏ p∈T,p)) := by
  have p2 : ∀ p∈P, p.Prime ∧ p≠2 := fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩
  have K : ∀ q : ℕ, q.Prime → q∣z^e → q∈({z}:Finset ℕ) := prime_dvd_prime_pow hz
  have off {q : ℕ} (hn : q≠z) : q∉({z}:Finset ℕ) := by simpa using hn
  obtain ⟨child,root,unique,sep,_,_,_,_⟩ := facts p2 K E
  obtain ⟨T,sub,roots,edges,_,incoming⟩ := component_set (D:=1) cs
    (fun q hq => unique q (hP q hq).1 (hP q hq).2.1 (off (hP q hq).2.2))
    (fun q hq => sep q (hP q hq).1 (hP q hq).2.1 (off (hP q hq).2.2))
    (fun q hq hd => False.elim ((hP q hq).1.not_dvd_one hd))
    (fun q hq hd => False.elim ((hP q hq).1.not_dvd_one hd))
  refine ⟨T,sub,roots,edges,incoming,?_⟩
  intro free
  let X := C*(∏ p∈T,(p+1))
  have cpos := Nat.pos_of_dvd_of_pos cs (by positivity)
  have pluspos : 0<∏ p∈T,(p+1) := Finset.prod_pos fun _ _ => by omega
  have nz : X≠0 := (Nat.mul_pos cpos pluspos).ne'
  have noZ : ¬z∣X := by
    intro div
    rcases hz.dvd_mul.mp div with d|d
    · exact cz d
    obtain ⟨p,hp,dp⟩ := (hz.prime.dvd_finsetProd_iff _).mp d
    exact free p hp dp
  have all : X∣(2^a+1)*(1+z^e)*(∏ p∈P,(p+1)) :=
    (mul_dvd_mul cs (Finset.prod_dvd_prod_of_subset T P (fun p : ℕ => p+1) sub)).trans
      ⟨1+z^e,by ring⟩
  have support := fun q pr n2 nZ => component_primes cs sub
    (fun i hi h2 hz => root i hi h2 (off hz)) (fun i hi h2 hz => child i hi h2 (off hz))
    roots edges incoming (q:=q) pr n2 nZ
  refine ⟨X.factorization 2,factor_zero nz noZ (fun q hq => hP q (sub hq)) support ?_⟩
  intro q hq sq
  exact S_sq p2 K E (hP q (sub hq)).1 (hP q (sub hq)).2.1 (off (hP q (sub hq)).2.2)
    ((show q*q∣X by simpa only [pow_two] using sq).trans all)

private def mass (P : Finset ℕ) : ℚ := ∏ p∈P,((p:ℚ)+1)/p

private theorem mass_ratio {P : Finset ℕ} :
    mass P=(∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := Finset.prod_div_distrib _ _

private theorem mass_subset {T P : Finset ℕ} (sub : T⊆P) (pr : ∀ p∈P,p.Prime) : mass T≤ mass P := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro q _; positivity
  intro q hq _
  have pos : (0:ℚ)<q := by exact_mod_cast (pr q hq).pos
  exact (one_le_div pos).mpr (by linarith)

private theorem small_mass {P T : Finset ℕ} {a e z : ℕ} (pr : ∀ p∈P,p.Prime)
    (eq : (2^a+1)*(1+z^e)*(∏p∈P,(p+1))=2^(a+1)*z^e*(∏p∈P,p))
    (th : 3∈P) (fv : 5∈P) (sub : T⊆P) (nt : 3∉T) (nf : 5∉T) :
    mass T<5/4 := by
  have pos : (0:ℚ)<∏p∈P,(p:ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast (pr p hp).pos
  have castEq := congrArg (fun i : ℕ=>(i:ℚ)) eq
  push_cast at castEq
  rw [pow_succ] at castEq
  have global : mass P < 2 := by
    have product : ((2:ℚ)^a+1)*(1+(z:ℚ)^e)*mass P=2*(2:ℚ)^a*(z:ℚ)^e := by
      rw [mass_ratio,←mul_div_assoc,div_eq_iff pos.ne']
      convert castEq using 1
      ring
    have mult : (0:ℚ)<((2:ℚ)^a+1)*(1+(z:ℚ)^e) := by positivity
    apply (mul_lt_mul_iff_right₀ mult).mp
    rw [product]
    nlinarith [show (0:ℚ)≤2^a by positivity,show (0:ℚ)≤(z:ℚ)^e by positivity]
  have no35 : 3∉insert 5 T := by simp [nt]
  have hsub : insert 3 (insert 5 T)⊆P := insert_subset th (insert_subset fv sub)
  have part := (mass_subset hsub pr).trans_lt global
  unfold mass at part ⊢
  rw [prod_insert no35,prod_insert nf] at part
  norm_num at part
  rw [Finset.prod_div_distrib]
  linarith

theorem force_in_window {P : Finset ℕ} {a e z C b : ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠z) (hz : z.Prime)
    (E : (2^a+1)*(1+z^e)*(∏p∈P,(p+1))=2^(a+1)*z^e*(∏p∈P,p))
    (th : 3∈P) (fv : 5∈P) (root5 : 5∣2^a+1)
    (cs : C∣2^a+1) (cz : ¬z∣C) (c5 : ¬5∣C)
    (lower : 2^b<C) (upper : 5*C≤4*2^(b+1)) :
    ∃ T : Finset ℕ, T⊆P ∧
      (∀ q∈P, q∣2^a+1 → (q∈T ↔ q∣C)) ∧
      (∀ q∈P, ∀ r∈P, q∣r+1 → (q∈T ↔ r∈T)) ∧
      (∀ q∈T, q∣C ∨ ∃ r∈T, q∣r+1) ∧ ∃ r∈T, z∣r+1 := by
  obtain ⟨T,sub,roots,edges,incoming,dyadic⟩ := source_component hP hz E cs cz
  refine ⟨T,sub,roots,edges,incoming,?_⟩
  by_contra! no
  obtain ⟨k,eq⟩ := dyadic no
  have nf : 5∉T := fun h=>c5 ((roots 5 fv root5).mp h)
  have nt : 3∉T := fun h=>nf ((edges 3 th 5 fv (by decide)).mp h)
  have massCap := small_mass (fun p hp=>(hP p hp).1) E th fv sub nt nf
  have tq : (0:ℚ)<∏p∈T,(p:ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast (hP p (sub hp)).1.pos
  have meq : (C:ℚ)*mass T=2^k := by
    rw [mass_ratio,←mul_div_assoc,div_eq_iff tq.ne']
    simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using congrArg (fun x : ℕ=>(x:ℚ)) eq
  have atLeast : (1:ℚ)≤ mass T := by
    have use := mass_subset (Finset.empty_subset T) (fun p hp=>(hP p (sub hp)).1)
    simpa [mass] using use
  have cpos : (0:ℚ)<C := by exact_mod_cast (Nat.zero_le _).trans_lt lower
  have low : (2:ℚ)^b < 2^k := (show (2:ℚ)^b < C by exact_mod_cast lower).trans_le (by nlinarith only [meq,mul_le_mul_of_nonneg_left atLeast cpos.le])
  have high : (2:ℚ)^k < 2^(b+1) := by
    have up : (5:ℚ)*C≤4*2^(b+1) := by exact_mod_cast upper
    nlinarith only [meq,mul_lt_mul_of_pos_left massCap cpos,up]
  have i1 := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp low
  have i2 := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ)<2)).mp high
  omega

private theorem residues_five (k : ℕ) : 2^(4*k)%5=1 := by
  have m : (2:ℕ)^4 ≡ 1 [MOD 5] := by decide
  have h : 2^(4*k) ≡ 1 [MOD 5] := by simpa [pow_mul] using m.pow k
  exact h

/-- The large factor exceeds 2^p and the small one, after removing 5, exceeds 2^(p-3).
Neither can reach the next power of 2 with less than five quarters of abundancy. -/
theorem binary_windows {k : ℕ} (hk : 1≤k) :
    let X := 2^(8*k+3)
    let Y := 2^(4*k+2)
    let U := X+Y+1
    let W := X+1-Y
    5∣W ∧ ¬5∣U ∧ 2^(8*k+3)<U ∧ 5*U≤4*2^((8*k+3)+1) ∧
      2^(8*k)<W/5 ∧ 5*(W/5)≤4*2^(8*k+1) ∧ Nat.Coprime U (W/5) := by
  dsimp only
  have H : 2^(4*k+2)≤2^(8*k) := Nat.pow_le_pow_right (by decide) (by omega)
  have pos : 0<2^(8*k) := by positivity
  have X : 2^(8*k+3)=8*2^(8*k) := by rw [pow_add];ring
  have xx : 2^(8*k+3)%5=3 := by
    rw [show 8*k+3=4*(2*k)+3 by omega,pow_add,Nat.mul_mod,residues_five]; decide
  have yy : 2^(4*k+2)%5=4 := by
    rw [pow_add,Nat.mul_mod,residues_five]; decide
  have div : 5∣2^(8*k+3)+1-2^(4*k+2) := Nat.dvd_of_mod_eq_zero (by omega)
  have times := Nat.mul_div_cancel' div
  have plus : ¬5∣2^(8*k+3)+2^(4*k+2)+1 := by omega
  have bounds (D Y Q : ℕ) (dpos : 0<D) (hy : 0<Y) (le : Y≤D) (eq : 5*Q=8*D+1-Y) :
      8*D<8*D+Y+1 ∧ 5*(8*D+Y+1)≤4*((8*D)*2) ∧ D<Q ∧ 5*Q≤4*(D*2) := by omega
  have bb := bounds (2^(8*k)) (2^(4*k+2)) _ pos (by positivity) H (by rw [←X]; exact times)
  refine ⟨div,plus,?_,?_,bb.2.2.1,?_,?_⟩
  · simpa only [X] using bb.1
  · simpa only [pow_succ 2 (8*k+3),X] using bb.2.1
  · simpa only [pow_succ 2 (8*k)] using bb.2.2.2
  · apply Nat.coprime_of_dvd
    intro q pq hu hv
    have hw : q∣2^(8*k+3)+1-2^(4*k+2) := hv.trans (Nat.div_dvd_of_dvd div)
    have diff : q∣2*2^(4*k+2) := by
      have dd := Nat.dvd_sub hu hw
      convert dd using 1
      omega
    have qt : q∣2 := pq.dvd_of_dvd_pow (show q∣2^(4*k+2+1) by rwa [pow_succ,mul_comm] )
    have eq := (Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp qt
    subst q
    have even1 : 2∣2^(8*k+3) := dvd_pow dvd_rfl (by omega)
    have even2 : 2∣2^(4*k+2) := dvd_pow dvd_rfl (by omega)
    omega

/-- Different coprime source divisors have disjoint descendant components. -/
theorem disjoint_components {a C D : ℕ} {P T U : Finset ℕ}
    (hP : ∀q∈P, q.Prime ∧ q≠2) (cp : Nat.Coprime C D) (cd : C∣2^a+1)
    (sT : T⊆P)
    (rootsU : ∀ q∈P, q∣2^a+1 → (q∈U ↔ q∣D))
    (edgesU : ∀ q∈P, ∀ r∈P, q∣r+1 → (q∈U ↔ r∈U))
    (inT : ∀q∈T, q∣C ∨ ∃r∈T,q∣r+1) : Disjoint T U := by
  classical
  by_contra h
  obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp h
  have hh : (T∩U).Nonempty := ⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩
  let v := (T∩U).max' hh
  obtain ⟨vt,vu⟩ := mem_inter.mp (show v∈T∩U from Finset.max'_mem _ _)
  rcases inT v vt with root|⟨r,rt,dvd⟩
  · have d := (rootsU v (sT vt) (root.trans cd)).mp vu
    exact (Nat.Prime.not_coprime_iff_dvd.mpr (by exact ⟨v,(hP v (sT vt)).1,root,d⟩)) cp
  · have ru := (edgesU v (sT vt) r (sT rt) dvd).mp vu
    have high : r≤v := Finset.le_max' _ _ (mem_inter.mpr ⟨rt,ru⟩)
    have pv := hP v (sT vt)
    have pr := hP r (sT rt)
    have ge := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pv.1 pv.2 pr.1 pr.2 dvd
    have := pv.1.two_le
    omega
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one five_dvd_two_pow_add_one two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1 (odd_half_divisor)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2 (aurifeuillian_factor dvd_four_pow_add_one_ge)

/-- In any finite component, every prime is bounded by the integer feeding the roots. -/
theorem bounded_by_source {C : ℕ} {T : Finset ℕ} (cpos : C≠0)
    (pr : ∀p∈T, p.Prime ∧ p≠2) (inc : ∀p∈T, p∣C ∨ ∃r∈T,p∣r+1)
    {q : ℕ} (hq : q∈T) : q≤C := by
  have ne : T.Nonempty := ⟨q,hq⟩
  let u := T.max' ne
  have um : u∈T := Finset.max'_mem _ _
  have le : q≤u := Finset.le_max' _ _ hq
  rcases inc u um with d|⟨r,rm,child⟩
  · exact le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero cpos) d)
  have ru : r≤u := Finset.le_max' _ _ rm
  have ord := two_mul_le (pr u um).1 (pr u um).2 (pr r rm).1 (pr r rm).2 child
  have low := (pr u um).1.two_le
  omega

/-- Distinct bounded ordinary divisors from the two disjoint Aurifeuillean components
both pay a factor of the repeated odd prime. The conclusion needs none of the extra
restrictions on v_z(n), v₂(n) mod 20, or v₂(n) mod 28 from the original target. -/
theorem two_bounded_donors {p n z : ℕ} (prime : p.Prime) (large : 127<p)
    (index : p%8=3) (perfect : Erdos1052.IsUnitaryPerfect n)
    (zlow : 7≤z) (zhigh : z≤331)
    (rep : ∀r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=z)
    (even : padicValNat 2 n%4=2) (dp : p∣padicValNat 2 n/2) :
    let X := 2^p
    let Y := 2^((p+1)/2)
    ∃ S T : Finset ℕ, S⊆n.primeFactors ∧ T⊆n.primeFactors ∧ Disjoint S T ∧
      (∀q∈S, q.Prime ∧ q≠2 ∧ q≠z ∧ (q∣X+Y+1 ∨ ∃r∈S,q∣r+1)) ∧
      (∀q∈T, q.Prime ∧ q≠2 ∧ q≠z ∧ (q∣(X+1-Y)/5 ∨ ∃r∈T,q∣r+1)) ∧
      ∃ r∈S, ∃ s∈T, r≠s ∧ r≤X+Y+1 ∧ s≤(X+1-Y)/5 ∧ z∣r+1 ∧ z∣s+1 := by
  let k := p/8
  have ep : p=8*k+3 := by dsimp [k];omega
  have eh : (p+1)/2=4*k+2 := by omega
  let U := 2^p+2^((p+1)/2)+1
  let W := 2^p+1-2^((p+1)/2)
  let B := W/5
  have zz := ((rep z).mpr rfl).1
  obtain ⟨zn,simple⟩ := simple_of_unique_repeated perfect.2.ne' rep
  let P := (n.primeFactors.erase 2).filter (fun r=>r∉({z}:Finset ℕ))
  let a := padicValNat 2 n
  obtain ⟨p2,E⟩ := kernel_balance_one perfect
    (Nat.mem_primeFactors.mpr ⟨zz,zn,perfect.2.ne'⟩) ((rep z).mpr rfl).2.1 simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^a+1)*(1+z^(n.factorization z))*(∏r∈P,(r+1))=2^(a+1)*z^(n.factorization z)*(∏r∈P,r) at E
  have prop (q : ℕ) (qm : q∈P) : q.Prime ∧ q≠2 ∧ q≠z :=
    ⟨(p2 q qm).1,(p2 q qm).2,fun e=>(mem_filter.mp qm).2 (mem_singleton.mpr e)⟩
  obtain ⟨th,fv,_,_⟩ := setup5 p2 zz zlow E even
  have root := odd_half_divisor even dp
  have kh : 1≤k := by omega
  have freq := binary_windows kh
  dsimp only at freq
  have definitions : (5∣W ∧ ¬5∣U ∧ 2^p<U ∧ 5*U≤4*2^(p+1) ∧
      2^(8*k)<B ∧ 5*B≤4*2^(8*k+1) ∧ Nat.Coprime U B) := by
    dsimp only [U,B,W]
    rw [eh,ep]
    exact freq
  obtain ⟨d5,u5,ulo,uhi,blo,bhi,co⟩ := definitions
  have split : W*U=4^p+1 := by
    have res := aurifeuillian_factor (4*k+1)
    have fst : 2*(4*k+1)+1=p := by omega
    have snd : 4*k+1+1=(p+1)/2 := by omega
    simpa only [W,U,fst,snd] using res
  have b5eq : 5*B=W := Nat.mul_div_cancel' d5
  have dU : U∣4^p+1 := split ▸ Nat.dvd_mul_left U W
  have dW : W∣4^p+1 := split ▸ Nat.dvd_mul_right W U
  have dB : B∣4^p+1 := (b5eq ▸ Nat.dvd_mul_left B 5).trans dW
  have noZ : ¬z∣4^p+1 := fun hd=>by
    have h := dvd_four_pow_add_one_ge prime large zz (by omega) hd
    omega
  have kernel : ∀q, q.Prime → q∣z^(n.factorization z) → q∈({z}:Finset ℕ) := prime_dvd_prime_pow zz
  obtain ⟨_,_,_,_,sq,_,_,_⟩ := facts p2 kernel E
  have noSq5 := sq 5 (by decide) (by decide) (by simp;omega)
  have b5 : ¬5∣B := by
    intro db
    have du : 5*5∣W := b5eq ▸ Nat.mul_dvd_mul_left 5 db
    exact noSq5 (du.trans (dW.trans root))
  have five := five_dvd_two_pow_add_one even
  obtain ⟨S,subS,sroot,sedge,sinc,r,rs,rd⟩ := force_in_window prop zz E th fv five
    (dU.trans root) (fun h=>noZ (h.trans dU)) u5 ulo uhi
  obtain ⟨T,subT,troot,tedge,tinc,s,st,sd⟩ := force_in_window prop zz E th fv five
    (dB.trans root) (fun h=>noZ (h.trans dB)) b5 blo bhi
  have dis := disjoint_components p2 co (dU.trans root) subS troot tedge sinc
  have withinU := bounded_by_source (by omega : U≠0) (fun q h=>p2 q (subS h)) sinc rs
  have withinB := bounded_by_source (by omega : B≠0) (fun q h=>p2 q (subT h)) tinc st
  have into {q : ℕ} (qm : q∈P) : q∈n.primeFactors := mem_of_mem_erase (mem_filter.mp qm).1
  exact ⟨S,T,fun _ h=>into (subS h),fun _ h=>into (subT h),dis,
    fun q h=>⟨(prop q (subS h)).1,(prop q (subS h)).2.1,(prop q (subS h)).2.2,sinc q h⟩,
    fun q h=>⟨(prop q (subT h)).1,(prop q (subT h)).2.1,(prop q (subT h)).2.2,tinc q h⟩,
    r,rs,s,st,fun e=>disjoint_left.mp dis rs (e ▸ st),withinU,withinB,rd,sd⟩
end OMA.Erdos1052AurifeuilleanDonors
#print axioms OMA.Erdos1052AurifeuilleanDonors.two_bounded_donors
