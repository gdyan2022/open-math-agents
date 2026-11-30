import FermatDyadicPredecessorCharge

/-! Adapt the forest and multiplicative-window arguments of @jaredsaintaubin,
reduction #44980 (7bb502cfe6), with its original option and collision
conditions. Each admissible dyadic leaf uses its verified predecessor
threshold. The actual optional filter also bounds finite sets of additional
ordinary prime factors. -/
namespace FermatDyadicPredecessor
open FermatWeightedDyadic (scales)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.Window1052
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (smooth_recip)

theorem weightedForest (P F A : Finset ℕ) {B y count : ℕ} (yp : y.Prime) (_yz : y≠65537)
    (data : ∀p∈P, p.Prime ∧ p≠2) (fcard : F.card ≤ count)
    (cover : ∀p∈P, ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r=65537 ∨ r=y ∨ r∈P∪F)
    (unique : ∀p∈P, ∀q∈P, ∀r∈P∪F, r∣p+1 → r∣q+1 → p=q)
    (_y2 : y≠2) (_apr : ∀r∈A,r.Prime) (_abig : ∀r∈A,7933≤r) (_acard : A.card≤55)
    (leafLarge : ∀p∈P,(∀r∈P, ¬r∣p+1) → ¬y∣p+1 → B<p)
    (leafAllowed : ∀p∈P,(∀r∈P, ¬r∣p+1) → ∀r : ℕ,r.Prime → r∣p+1 → r∈insert 2 (insert 223 A))
    (res : ∀p∈P,p%3=1) {S:Finset ℕ} {t:ℕ→ℕ} {c0:ℚ} (keep:∀p∈P,∀s∈scales,p+1=s*y → s∈S)
    (cert:∀s∈S,∀k:ℕ,k%6=2 → k<t s → ¬(k*(s*y-1)-1).Prime) (twos:∀s∈S,2≤t s) (farData:Far y A c0)
    {b : ℚ} (budget : 2*(count:ℚ)/(B+1) + 12/((B:ℚ)+1) +
      2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573) + coefficient S t c0*(1/(y:ℚ)) ≤ b) (small : b<1) :
    (∏p∈P, (1+1/(p:ℚ)))*(1-b)≤1 := by
  classical
  let child (A : Finset ℕ) (p : ℕ) : Prop := ∃r∈A, r∣p+1
  let pick (A : Finset ℕ) (p : ℕ) := if h : child A p then h.choose else 0
  have spec {A : Finset ℕ} {p : ℕ} (h : child A p) : pick A p∈A ∧ pick A p∣p+1 := by
    dsimp only [pick]; rw [dif_pos h]; exact h.choose_spec
  have inject {A T : Finset ℕ} (hA : A⊆P∪F) (hT : T⊆P) (hc : ∀p∈T,child A p) :
      Set.InjOn (pick A) T := by
    intro p hp q hq he
    have cp := spec (hc p hp)
    have cq := spec (hc q hq)
    exact unique p (hT hp) q (hT hq) _ (hA cp.1) cp.2 (he ▸ cq.2)
  let I := P.filter (child P)
  let L := P \ I
  let D := L.filter (fun p => y∣p+1)
  let U := L \ D
  let K := U.filter (child F)
  let H := U \ K
  have sI : I⊆P := Finset.filter_subset _ _
  have sL : L⊆P := Finset.sdiff_subset
  have sD : D⊆L := Finset.filter_subset _ _
  have sU : U⊆L := Finset.sdiff_subset
  have sK : K⊆U := Finset.filter_subset _ _
  have sH : H⊆U := Finset.sdiff_subset
  have noChild {p : ℕ} (hp : p∈L) : ∀r∈P, ¬r∣p+1 := by
    intro r hr dv
    obtain ⟨hpP,nI⟩ := Finset.mem_sdiff.mp hp
    exact nI (Finset.mem_filter.mpr ⟨hpP,r,hr,dv⟩)
  have high {p : ℕ} (hp : p∈U) : B<p := by
    obtain ⟨hpL,nD⟩ := Finset.mem_sdiff.mp hp
    exact leafLarge p (sL hpL) (noChild hpL) (fun dv => nD (Finset.mem_filter.mpr ⟨hpL,dv⟩))
  have ic (p : ℕ) (hp : p∈I) : child P p := (Finset.mem_filter.mp hp).2
  have kc (p : ℕ) (hp : p∈K) : child F p := (Finset.mem_filter.mp hp).2
  have kcard := (Finset.card_le_card_of_injOn (pick F) (fun p hp => (spec (kc p hp)).1)
    (inject Finset.subset_union_right (sK.trans (sU.trans sL)) kc)).trans fcard
  have kcharge : (∑p∈K,2/((p:ℚ)+1)) ≤ 2*(count:ℚ)/(B+1) := by
    have per (p : ℕ) (hp : p∈K) : (2:ℚ)/(p+1) ≤ 2/(B+1) := by
      have h : (B:ℚ) < p := by exact_mod_cast high (sK hp)
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    calc
      _ ≤ ∑ _p∈K, (2:ℚ)/(B+1) := Finset.sum_le_sum per
      _ = (K.card:ℚ)*(2/(B+1)) := by simp
      _ ≤ (count:ℚ)*(2/(B+1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast kcard) (by positivity)
      _ = _ := by ring
  have far {p : ℕ} (hp : p∈H) : p∈P := sL (sU (sH hp))
  have pure (p : ℕ) (hp : p∈H) (r : ℕ) (hr : r.Prime) (r2 : r≠2) (d : r∣p+1) :
      r=65537 ∨ r=1048573 := by
    obtain ⟨hpU,nK⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpP,nI⟩ := Finset.mem_sdiff.mp (sU hpU)
    rcases cover p hpP r hr r2 d with h|h|h
    · exact Or.inl h
    · subst r
      obtain ⟨hpL,nD⟩ := Finset.mem_sdiff.mp hpU
      exact (nD (Finset.mem_filter.mpr ⟨hpL,d⟩)).elim
    rcases Finset.mem_union.mp h with h|h
    · exact (nI (Finset.mem_filter.mpr ⟨hpP,r,h,d⟩)).elim
    · exact (nK (Finset.mem_filter.mpr ⟨hpU,r,h,d⟩)).elim
  have charge := twoPrimeLeafCharge H (B:=B) (by norm_num : Nat.Prime 65537)
    (by norm_num : Nat.Prime 1048573) (by decide)
    (fun p hp => high (sH hp))
    (fun p hp => (data p (far hp)).1.eq_two_or_odd.resolve_left (data p (far hp)).2) pure
  norm_num only [Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.reduceSub,
    show (65537:ℚ)-1=65536 by norm_num,show (1048573:ℚ)-1=1048572 by norm_num] at charge
  have hitCharge := FermatDyadicPredecessor.charge_from_members D A S t yp farData
    (fun p hp => res p (sL (sD hp)))
    (fun p hp => (data p (sL (sD hp))).1.eq_two_or_odd.resolve_left (data p (sL (sD hp))).2)
    (fun _ h => (Finset.mem_filter.mp h).2)
    (fun p hp => leafAllowed p (sL (sD hp)) (noChild (sD hp))) twos (fun p hp=>keep p (sL (sD hp)))
  let w:=rate (level y S t)
  have old (p:ℕ):w p≤2/((p:ℚ)+1):=rate_le (two_le_level twos p)
  have total : (∑p∈L,w p) ≤ b := by
    have split : (∑p∈H,w p) + (∑p∈K,w p) = ∑p∈U,w p := Finset.sum_sdiff sK
    have rest : (∑p∈U,w p) + (∑p∈D,w p) = ∑p∈L,w p := Finset.sum_sdiff sD
    have k':(∑p∈K,w p)≤_ := (Finset.sum_le_sum (fun p (_:p∈K)=>old p)).trans kcharge
    have h':(∑p∈H,w p)≤_ := (Finset.sum_le_sum (fun p (_:p∈H)=>old p)).trans charge
    change (∑p∈D,w p)≤_ at hitCharge
    rw [←rest,←split]
    linarith only [h',k',hitCharge,budget]
  have forest := FermatDyadicPredecessor.forest P I sI (pick P) (level y S t) (two_le_level twos)
    (fun p hp => (data p hp).1.two_le)
    (fun p hp => (spec (ic p hp)).1) (inject Finset.subset_union_left sI ic)
    (fun p hp => by
      let ch:=spec (ic p hp)
      exact multiplier (data _ ch.1).1 (data _ ch.1).2 (data p (sI hp)).1 (data p (sI hp)).2
        (res _ ch.1) (res p (sI hp)) ch.2 cert) total small
  have weq : (∏p∈P,(1+1/(p:ℚ))) = ∏p∈P,((p:ℚ)+1)/p := by
    apply Finset.prod_congr rfl
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (data p hp).1.ne_zero
    field_simp
  rwa [weq]

set_option maxHeartbeats 800000 in
theorem weightedWindow {n y B floorNat : ℕ} (opts : List ℕ)
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : 48≤n.factorization 2)
    (hz : 2≤n.factorization 65537) (yp : y.Prime) (hy : 2≤n.factorization y)
    (yl : 40422<y) (yz : y≠65537)
    (simple : ∀r : ℕ, r.Prime → r≠2 → r≠65537 → r≠y → ¬r^2∣n)
    (known : ∀p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ),p∣n)
    (opt : ∀p∈opts, 19423<p ∧ p≤B ∧ p≠65537 ∧ p≠y)
    (length : opts.length≤51)
    (gap : ∀p : ℕ, p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 →
      p∈([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ))
    (window : ∀p : ℕ, p.Prime → 40422<p → p≤B → p%3=1 →
      (∀q : ℕ, q.Prime → q≠2 → q∣p+1 → q∈[223,7933,19423] ++ 65537 :: opts) →
      (∀q : ℕ, q.Prime → q≠2 → q≠65537 → ¬q^2∣p+1) → p∈opts)
    {S:Finset ℕ} {t:ℕ→ℕ} {c0:ℚ} (keep:∀s∈scales,s*y-1∈n.primeFactors → s∈S)
    (cert:∀s∈S,∀k:ℕ,k%6=2 → k<t s → ¬(k*(s*y-1)-1).Prime) (twos:∀s∈S,2≤t s) (farData:FarFamily y ([7933,19423,65537,y]++opts).toFinset c0)
    {b : ℚ} (budget : 2*((10+opts.length:ℕ):ℚ)/(B+1)+12/((B:ℚ)+1)+
      2*((65537:ℚ)/65536*1048573/1048572-1-1/65537-1/1048573)+coefficient S t c0*(1/(y:ℚ))≤b) (small : b<1)
    (floorCheck : (floorNat:ℚ)/10000000000000 *
      ((1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)) ≤
      (34360432957/34359738368)*(1-b)) :
    ∃X : Finset ℕ, X=opts.toFinset.filter (·∈n.primeFactors) ∧ X⊆opts.toFinset ∧
      (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368 ∧
      (floorNat:ℚ)/10000000000000 ≤ (∏p∈X,(1+1/(p:ℚ))) ∧
      (∀ {p r : ℕ}, p∈X → r∈opts → r.Prime → r∣p+1 → r∈X) ∧
      (∀ {p q r : ℕ}, p∈X → q∈X → p≠q → r.Prime →
        r≠2 → r≠65537 → r≠y → r∣p+1 → r∣q+1 → False) ∧
      (∀U:Finset ℕ,(∀p∈U,p∈n.primeFactors ∧ p≠2 ∧ p≠65537 ∧ p≠y ∧ p∉([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ) ∧ p∉opts) →
        (∏p∈X,(1+1/(p:ℚ)))*(∏p∈U,(1+1/(p:ℚ)))≤34360432957/34359738368) ∧
      (∀p∈n.primeFactors,p≠2 → p≠65537 → p≠y → p∉([3,5,7,19,31,223,607,3967,7933,19423]:List ℕ) → p∉opts →
        (∏r∈X,(1+1/(r:ℚ)))*(1+1/(p:ℚ))≤34360432957/34359738368) := by
  classical
  let core : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423]
  let C := core.toFinset
  let X := opts.toFinset.filter (·∈n.primeFactors)
  let F := C∪X
  let P := n.primeFactors.filter (fun p => p≠2 ∧ p≠65537 ∧ p≠y ∧ p∉F)
  let R (A : Finset ℕ) := ∏p∈A,(1+1/(p:ℚ))
  let f (p : ℕ) := 1+1/(p:ℚ)^n.factorization p
  have hn0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have sval {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (pz : p≠65537) (py : p≠y) :
      n.factorization p=1 := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    have a := pr.factorization_pos_of_dvd hn0 d
    have a' := mt (pr.pow_dvd_iff_le_factorization hn0).mpr (simple p pr p2 pz py)
    omega
  have cdata {p : ℕ} (hp : p∈C) : p∈n.primeFactors ∧ 2<p ∧ p≤19423 := by
    have h : p∈core := List.mem_toFinset.mp hp
    have hpr : ∀q∈core, q.Prime ∧ 2<q ∧ q≤19423 := by
      intro q hq
      simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact ⟨Nat.mem_primeFactors.mpr ⟨(hpr p h).1,known p h,hn0⟩,(hpr p h).2⟩
  have xdata {p : ℕ} (hp : p∈X) : p∈n.primeFactors ∧ 19423<p ∧ p≤B ∧ p≠65537 ∧ p≠y :=
    ⟨(Finset.mem_filter.mp hp).2,opt p (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)⟩
  have pdata {p : ℕ} (hp : p∈P) : p∈n.primeFactors ∧ p≠2 ∧ p≠65537 ∧ p≠y ∧ p∉F := Finset.mem_filter.mp hp
  have ordinary {p : ℕ} (hp : p∈P∪F) : p∈n.primeFactors ∧ p≠2 ∧ p≠65537 ∧ p≠y := by
    rcases Finset.mem_union.mp hp with h|h
    · obtain ⟨mem,n2,nz,ny,_⟩ := pdata h
      exact ⟨mem,n2,nz,ny⟩
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨mem,lo,hi⟩ := cdata h
      exact ⟨mem,by omega,by omega,by omega⟩
    obtain ⟨mem,lo,_,hz,hy⟩ := xdata h
    exact ⟨mem,by omega,hz,hy⟩
  have expo {p : ℕ} (hp : p∈P∪F) : n.factorization p=1 :=
    let h:=ordinary hp; sval h.1 h.2.1 h.2.2.1 h.2.2.2
  have cMem {p : ℕ} (hp : p∈C) : p∈P∪F := Finset.mem_union_right _ (Finset.mem_union_left _ hp)
  have xMem {p : ℕ} (hp : p∈X) : p∈P∪F := Finset.mem_union_right _ (Finset.mem_union_right _ hp)
  have pMem {p : ℕ} (hp : p∈P) : p∈P∪F := Finset.mem_union_left _ hp
  have cp {r : ℕ} (hp : r.Prime) (h2 : r≠2) : r.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)).symm
  have succDiv {p r : ℕ} (mem : p∈n.primeFactors) (o : n.factorization p%2=1)
      (hr : r.Prime) (r2 : r≠2) (dv : r∣p+1) : r∈n.primeFactors := by
    have v := Nat.mem_primeFactors.mp mem
    exact Nat.mem_primeFactors.mpr ⟨hr,component_divisor hn v.1 v.2.1 (cp hr r2)
      (dv.trans (by simpa only [pow_one] using odd_multiple_factor (b:=p) (d:=1) o)),hn0⟩
  have cover {p : ℕ} (hp : p∈n.primeFactors) (p2 : p≠2) (pz : p≠65537) (py : p≠y) : p∈P∪F := by
    by_cases knownF : p∈F
    · exact Finset.mem_union_right _ knownF
    exact pMem (Finset.mem_filter.mpr ⟨hp,p2,pz,py,knownF⟩)
  have fcard : F.card ≤ 10+opts.length := by
    have ccard : C.card=10 := by decide
    have xc := (Finset.card_le_card (Finset.filter_subset (·∈n.primeFactors) opts.toFinset)).trans opts.toFinset_card_le
    exact (Finset.card_union_le C X).trans (by rw [ccard]; exact Nat.add_le_add_left xc _)
  let slots : List ℕ := [223,7933,19423]
  have spent : ∀r∈core,r∉slots → ∃t∈core,r∣t+1 := by
    intro r hr free
    simp only [core,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨5,by decide,by decide⟩
    · exact ⟨19,by decide,by decide⟩
    · exact ⟨223,by decide,by decide⟩
    · exact ⟨607,by decide,by decide⟩
    · exact ⟨3967,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact ⟨19423,by decide,by decide⟩
    · exact ⟨7933,by decide,by decide⟩
    · exact (free (by decide)).elim
    · exact (free (by decide)).elim
  have openSlot {p r : ℕ} (hp : p∈P) (hr : r∈C) (d : r∣p+1) : r∈slots := by
    by_contra bad
    obtain ⟨t,ht,dr⟩ := spent r (List.mem_toFinset.mp hr) bad
    have htC : t∈C := List.mem_toFinset.mpr ht
    obtain ⟨rm,r2,rz,ry⟩ := ordinary (cMem hr)
    have pr := (Nat.mem_primeFactors.mp rm).1
    have eq := pairOddCollision hn (pdata hp).1 (cdata htC).1 (by simp [expo (pMem hp)])
      (by simp [expo (cMem htC)]) (cp pr r2) (simple r pr r2 rz ry) d dr
    exact (pdata hp).2.2.2.2 (eq ▸ Finset.mem_union_left _ htC)
  have divCover (p : ℕ) (hp : p∈P) (r : ℕ) (pr : r.Prime) (r2 : r≠2) (dv : r∣p+1) :
      r=65537 ∨ r=y ∨ r∈P∪F := by
    by_cases z : r=65537
    · exact Or.inl z
    by_cases e : r=y
    · exact Or.inr (Or.inl e)
    exact Or.inr (Or.inr (cover (succDiv (pdata hp).1 (by simp [expo (pMem hp)]) pr r2 dv) r2 z e))
  have leafOpts {p : ℕ} (hp : p∈P) (leaf : ∀r∈P,¬r∣p+1)
      {r : ℕ} (pr : r.Prime) (r2 : r≠2) (dv : r∣p+1) : r=65537 ∨ r=y ∨ r∈slots++opts := by
    rcases divCover p hp r pr r2 dv with z|e|h
    · exact Or.inl z
    · exact Or.inr (Or.inl e)
    rcases Finset.mem_union.mp h with h|h
    · exact (leaf r h dv).elim
    rcases Finset.mem_union.mp h with h|h
    · exact Or.inr (Or.inr (List.mem_append_left opts (openSlot hp h dv)))
    · exact Or.inr (Or.inr (List.mem_append_right slots (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)))
  let names : List ℕ := [7933,19423,65537,y]++opts
  let A := names.toFinset.filter (·∈n.primeFactors)
  have ap (r : ℕ) (hr : r∈A) := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hr).2).1
  have abig (r : ℕ) (hr : r∈A) : 7933≤r := by
    rcases List.mem_append.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hr).1) with h|h
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      omega
    · have := (opt r h).1; omega
  have acard : A.card≤55 := by
    have le : A.card≤names.length := (Finset.card_le_card (Finset.filter_subset (·∈n.primeFactors) names.toFinset)).trans names.toFinset_card_le
    have len : names.length=4+opts.length := by simp [names]; omega
    clear * - le len length
    omega
  have lowerP {p : ℕ} (hp : p∈P) : 49468≤p := by
    obtain ⟨pm,p2,pz,py,pf⟩ := pdata hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    by_contra! low
    exact pf (Finset.mem_union_left _ (List.mem_toFinset.mpr (gap p pr p2 dv (simple p pr p2 pz py) low)))
  have resP {p : ℕ} (hp : p∈P) : p%3=1 := by
    have lo := lowerP hp
    have pr := (Nat.mem_primeFactors.mp (pdata hp).1).1
    have np : ¬3∣p := by intro d; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp d; omega
    have ns : ¬3∣p+1 := fun d => (show (3:ℕ)∉slots by decide) (openSlot hp (show 3∈C by decide) d)
    omega
  have sufficient (p : ℕ) (hp : p∈P) (leaf : ∀r∈P,¬r∣p+1) (miss : ¬y∣p+1) : B<p := by
    by_contra! bound
    obtain ⟨pm,p2,pz,py,pf⟩ := pdata hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pm
    have lo := lowerP hp
    have residue := resP hp
    have inL := window p pr (by omega) bound residue (by
      intro r rpr r2 d
      rcases leafOpts hp leaf rpr r2 d with rz|ry|rs
      · exact List.mem_append_right slots (List.mem_cons.mpr (Or.inl rz))
      · exact (miss (ry ▸ d)).elim
      rcases List.mem_append.mp rs with h|h
      · exact List.mem_append_left (65537::opts) h
      · exact List.mem_append_right slots (List.mem_cons_of_mem _ h)) (by
      intro q hq q2 qz ds
      by_cases qy : q=y
      · subst q; exact miss ((dvd_pow_self y (by decide : 2≠0)).trans ds)
      exact simple q hq q2 qz qy (component_divisor hn pr dv ((cp hq q2).pow_left 2)
        (by simpa only [expo (pMem hp),pow_one] using ds)))
    exact pf (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr inL,pm⟩))
  have allowed (p : ℕ) (hp : p∈P) (leaf : ∀r∈P,¬r∣p+1)
      (r : ℕ) (rpr : r.Prime) (d : r∣p+1) : r∈insert 2 (insert 223 A) := by
    by_cases r2 : r=2
    · exact Finset.mem_insert.mpr (Or.inl r2)
    by_cases rc : r=223
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl rc))
    apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
    have inNames : r∈names := by
      rcases leafOpts hp leaf rpr r2 d with rz|ry|rs
      · exact List.mem_append_left opts (by simp [rz])
      · exact List.mem_append_left opts (by simp [ry])
      rcases List.mem_append.mp rs with rs|rs
      · simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at rs
        rcases rs with bad|h|h
        · exact (rc bad).elim
        · exact List.mem_append_left opts (by simp [h])
        · exact List.mem_append_left opts (by simp [h])
      · exact List.mem_append_right _ rs
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr inNames,succDiv (pdata hp).1 (by simp [expo (pMem hp)]) rpr r2 d⟩
  have tail := weightedForest P F A yp yz
    (fun p hp => ⟨(Nat.mem_primeFactors.mp (pdata hp).1).1,(ordinary (pMem hp)).2.1⟩) fcard
    divCover
    (by
      intro p hp q hq r hr dp dq
      obtain ⟨rm,r2,rz,ry⟩ := ordinary hr
      have prime := (Nat.mem_primeFactors.mp rm).1
      exact pairOddCollision hn (pdata hp).1 (pdata hq).1 (by simp [expo (pMem hp)])
        (by simp [expo (pMem hq)]) (cp prime r2) (simple r prime r2 rz ry) dp dq) (by omega) ap abig acard sufficient allowed (fun _ h => resP h) (fun p hp s hs e=>keep s hs (by simpa only [←e,Nat.add_sub_cancel] using (pdata hp).1)) cert twos (farData A (Finset.filter_subset _ _) ap abig acard) budget small
  have memOf {p : ℕ} (pr : p.Prime) (pos : 0<n.factorization p) : p∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_factorization_pos pos.ne',hn0⟩
  have zmem := memOf (by norm_num : Nat.Prime 65537) (by omega)
  have ymem := memOf yp (by omega)
  have tmem := memOf Nat.prime_two (by omega)
  have allFac : n.primeFactors=insert 2 (insert 65537 (insert y (P∪F))) := by
    ext p
    simp only [Finset.mem_insert]
    constructor
    · intro hp
      by_cases t : p=2
      · exact Or.inl t
      by_cases z : p=65537
      · exact Or.inr (Or.inl z)
      by_cases u : p=y
      · exact Or.inr (Or.inr (Or.inl u))
      exact Or.inr (Or.inr (Or.inr (cover hp t z u)))
    · rintro (rfl|rfl|rfl|h)
      · exact tmem
      · exact zmem
      · exact ymem
      · exact (ordinary h).1
  have noY : y∉P∪F := fun h => (ordinary h).2.2.2 rfl
  have noZ : 65537∉insert y (P∪F) := by
    intro h; exact (ordinary ((Finset.mem_insert.mp h).resolve_left yz.symm)).2.2.1 rfl
  have no2 : 2∉insert 65537 (insert y (P∪F)) := by
    intro h
    exact (ordinary ((Finset.mem_insert.mp ((Finset.mem_insert.mp h).resolve_left (by decide))).resolve_left (by omega))).2.1 rfl
  have pc : Disjoint P F := Finset.disjoint_left.mpr (fun _ hp => (pdata hp).2.2.2.2)
  have cx : Disjoint C X := Finset.disjoint_left.mpr (fun _ hc hx => (Nat.not_lt_of_ge (cdata hc).2.2) (xdata hx).2.1)
  have red (A : Finset ℕ) (sub : A⊆P∪F) : (∏p∈A,f p)=R A := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [f,expo (sub hp)]
  have bal : (∏p∈n.primeFactors,f p)=2 := unitComponentBalance hn
  change (∏p∈n.primeFactors,f p)=2 at bal
  rw [allFac,Finset.prod_insert no2,Finset.prod_insert noZ,Finset.prod_insert noY,
    Finset.prod_union pc,Finset.prod_union cx,red P (fun _ h=>pMem h),red C (fun _ h=>cMem h),
    red X (fun _ h=>xMem h),show R C=68719476736/34360432957 from coreRatioValue] at bal
  have exactG : f 2*f 65537*f y*R X*R P=34360432957/34359738368 := by
    linear_combination (34360432957/68719476736:ℚ)*bal
  have one (p : ℕ) : 1≤f p := le_add_of_nonneg_right (div_nonneg zero_le_one (pow_nonneg (Nat.cast_nonneg p) _))
  have rone (A : Finset ℕ) : 1≤R A := by simpa only [Finset.prod_empty] using weightsBySubset (Finset.empty_subset A)
  have componentBound {p e : ℕ} (pr : p.Prime) (le : e≤n.factorization p) : f p≤1+1/(p:ℚ)^e := by
    have h : (1:ℚ)≤p := by exact_mod_cast pr.one_le
    have pos : (0:ℚ)<p := by exact_mod_cast pr.pos
    exact add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (pow_pos pos _) (pow_le_pow_right₀ h le))
  have co1 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one 2) (one 65537)) (one y)
  have cnon := zero_le_one.trans co1
  have amax := componentBound Nat.prime_two ha
  have zmax := componentBound (by norm_num : Nat.Prime 65537) hz
  have ymax := componentBound yp hy
  have cmax := mul_le_mul (mul_le_mul amax zmax (zero_le_one.trans (one 65537)) (by norm_num))
    ymax (zero_le_one.trans (one y)) (by norm_num)
  let M : ℚ := (1+1/(2:ℚ)^48)*(1+1/(65537:ℚ)^2)*(1+1/(y:ℚ)^2)
  have Mpos : 0<M := lt_of_lt_of_le zero_lt_one (co1.trans cmax)
  have boundHi : R X ≤ 34360432957/34359738368 := by
    rw [←exactG]
    calc
      R X = R X*1 := by ring
      _ ≤ R X*((f 2*f 65537*f y)*R P) := mul_le_mul_of_nonneg_left
        (one_le_mul_of_one_le_of_one_le co1 (rone P)) (zero_le_one.trans (rone X))
      _ = _ := by ring
  have lhs : M*((floorNat:ℚ)/10000000000000) ≤ M*R X := by
    calc
      _ = (floorNat:ℚ)/10000000000000*M := mul_comm _ _
      _ ≤ _ := floorCheck
      _ = (f 2*f 65537*f y*R X)*(R P*(1-b)) := by rw [←exactG]; ring
      _ ≤ (f 2*f 65537*f y*R X)*1 := mul_le_mul_of_nonneg_left tail (mul_nonneg cnon (zero_le_one.trans (rone X)))
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right cmax (zero_le_one.trans (rone X))
  have oddData {p : ℕ} (h : p∈X) : p∈n.primeFactors ∧ n.factorization p%2=1 :=
    ⟨(xdata h).1,by simp [expo (xMem h)]⟩
  have more (U:Finset ℕ) (eligible:∀p∈U,p∈n.primeFactors ∧ p≠2 ∧ p≠65537 ∧ p≠y ∧ p∉core ∧ p∉opts) :
      R X*R U≤34360432957/34359738368:=by
    have subU:U⊆P:=by
      intro p hp
      obtain ⟨pf,p2,pz,py,pc,po⟩:=eligible p hp
      apply Finset.mem_filter.mpr
      refine ⟨pf,p2,pz,py,?_⟩
      intro hit
      rcases Finset.mem_union.mp hit with c|x
      · exact pc (List.mem_toFinset.mp c)
      · exact po (List.mem_toFinset.mp (Finset.mem_filter.mp x).1)
    have le:R U≤R P:=weightsBySubset subU
    have rx:=zero_le_one.trans (rone X)
    have rp:=zero_le_one.trans (rone P)
    calc R X*R U ≤ R X*R P := mul_le_mul_of_nonneg_left le rx
         _ = 1*(R X*R P) := (one_mul _).symm
         _ ≤ (f 2*f 65537*f y)*(R X*R P) := mul_le_mul_of_nonneg_right co1 (mul_nonneg rx rp)
         _ = _ := by rw [←exactG]; ring
  refine ⟨X,rfl,Finset.filter_subset _ _,boundHi,(mul_le_mul_iff_right₀ Mpos).mp lhs,?_,?_,more,?_⟩
  · intro p r hp hr pr d
    have rlo := (opt r hr).1
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hr,
      succDiv (oddData hp).1 (oddData hp).2 pr (by omega) d⟩
  · intro p q r hp hq ne pr r2 rz ry dp dq
    exact ne (pairOddCollision hn (oddData hp).1 (oddData hq).1 (oddData hp).2 (oddData hq).2
      (cp pr r2) (simple r pr r2 rz ry) dp dq)
  · intro p hp np nz ny nc no
    have result:=more {p} (by
      intro q hq
      obtain rfl:=Finset.mem_singleton.mp hq
      exact ⟨hp,np,nz,ny,nc,no⟩)
    simpa only [R,Finset.prod_singleton] using result

end FermatDyadicPredecessor
#print axioms FermatDyadicPredecessor.weightedForest
#print axioms FermatDyadicPredecessor.weightedWindow
