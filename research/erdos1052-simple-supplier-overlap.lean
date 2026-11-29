import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1

/-! Farhi, theorem 2.3 (2005), DOI 10.1016/j.crma.2005.09.019, gives
product/lcm divisibility by H! on a consecutive interval of diameter H.
Farhi and Kane (arXiv:0808.1507) study the same quotient. We give the
subset version, then use the factorial for simultaneous residual
valuations from different donor intervals in @mattdorman’s exact unitary
perfect target (#57576). At each prime remove the largest donor; dividing
the shifts by 2q also removes one contribution per remaining donor.
@PianothShaveck (06cef9eabc) uses a derivative gcd to detect multiple
occurrences among all unitary factors. The lcm quotient here instead
retains exact excess valuations among simple factors; the outside product
accounts for saturation. No global bound on the target count follows. -/
namespace OMA.SupplierOverlap
open Finset
variable {ι : Type*} [DecidableEq ι]

def excess (s : Finset ι) (f : ι → ℕ) : ℕ := (∏i∈s,f i)/s.lcm f

omit [DecidableEq ι] in
theorem lcm_dvd_product (s : Finset ι) (f : ι → ℕ) : s.lcm f ∣ ∏i∈s,f i :=
  lcm_dvd fun _ hi => dvd_prod_of_mem _ hi

omit [DecidableEq ι] in
theorem lcm_ne_zero {s : Finset ι} {f : ι → ℕ} (pos : ∀i∈s,f i≠0) :
    s.lcm f≠0 := by
  intro h
  have d := lcm_dvd_product s f
  rw [h,zero_dvd_iff] at d
  exact (prod_ne_zero_iff.mpr pos) d

omit [DecidableEq ι] in
theorem excess_mul_lcm (s : Finset ι) (f : ι → ℕ) :
    excess s f * s.lcm f = ∏i∈s,f i := Nat.div_mul_cancel (lcm_dvd_product s f)

theorem excess_union {s t : Finset ι} {f : ι → ℕ} (sep : Disjoint s t)
    (sf : ∀i∈s,f i≠0) (tf : ∀i∈t,f i≠0) :
    excess (s∪t) f = excess s f * excess t f * Nat.gcd (s.lcm f) (t.lcm f) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (lcm_ne_zero (s:=s∪t)
    (fun i hi => (mem_union.mp hi).elim (sf i) (tf i))))
  rw [excess_mul_lcm,prod_union sep,lcm_union]
  change _ = _ * _ * Nat.gcd _ _ * Nat.lcm _ _
  rw [mul_assoc _ (Nat.gcd _ _),Nat.gcd_mul_lcm]
  rw [←excess_mul_lcm s f,←excess_mul_lcm t f]
  ac_rfl

theorem valuation_lcm {s : Finset ι} {f : ι → ℕ} (nz : ∀i∈s,f i≠0) (q : ℕ) :
    (s.lcm f).factorization q = s.sup (fun i => (f i).factorization q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    rw [lcm_insert,sup_insert]
    change (Nat.lcm (f i) (s.lcm f)).factorization q = _
    have s0 : ∀j∈s,f j≠0 := fun j hj => nz j (mem_insert_of_mem hj)
    rw [Nat.factorization_lcm (nz i (mem_insert_self i s)) (lcm_ne_zero s0),Finsupp.sup_apply,ih s0]

theorem valuation_excess {s : Finset ι} {f : ι → ℕ} (nz : ∀i∈s,f i≠0) (q : ℕ) :
    (excess s f).factorization q = (∑i∈s,(f i).factorization q) - s.sup (fun i => (f i).factorization q) := by
  rw [excess,Nat.factorization_div (lcm_dvd_product s f),Finsupp.tsub_apply,
    Nat.factorization_prod nz,Finsupp.finsetSum_apply,valuation_lcm nz]

theorem prime_dvd_lcm_iff {q : ℕ} (pq : q.Prime) (s : Finset ι) (f : ι → ℕ) :
    q∣s.lcm f ↔ ∃i∈s,q∣f i := by
  induction s using Finset.induction_on with
  | empty => simp [pq.not_dvd_one]
  | @insert i s hi ih =>
    rw [lcm_insert]
    change q∣Nat.lcm (f i) (s.lcm f) ↔ _
    have dir : q∣Nat.lcm (f i) (s.lcm f) ↔ q∣f i ∨ q∣s.lcm f := by
      constructor
      · intro h
        exact pq.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul _ _))
      · exact fun h => h.elim (fun d => d.trans (Nat.dvd_lcm_left _ _)) (fun d => d.trans (Nat.dvd_lcm_right _ _))
    rw [dir,ih]
    simp

theorem prime_dvd_excess_iff {s : Finset ι} {f : ι → ℕ} (nz : ∀i∈s,f i≠0) {q : ℕ} (pq : q.Prime) :
    q∣excess s f ↔ 2≤(s.filter (fun i => q∣f i)).card := by
  induction s using Finset.induction_on with
  | empty => simp [excess,pq.not_dvd_one]
  | @insert i s hi ih =>
    have si : Disjoint ({i}:Finset ι) s := by simpa using hi
    have snz : ∀j∈s,f j≠0 := fun j hj => nz j (mem_insert_of_mem hj)
    have inz : ∀j∈({i}:Finset ι), f j≠0 := by simpa using nz i (mem_insert_self i s)
    have single : excess {i} f=1 := by
      simpa only [excess,prod_singleton,lcm_singleton,normalize_eq] using Nat.div_self (Nat.pos_of_ne_zero (nz i (mem_insert_self i s)))
    rw [← singleton_union,excess_union si inz snz,single,one_mul]
    rw [pq.dvd_mul,Nat.dvd_gcd_iff]
    simp only [Finset.lcm_singleton,normalize_eq,prime_dvd_lcm_iff pq,ih snz,singleton_union]
    have ip : i∉s.filter (fun j => q∣f j) := fun h => hi (mem_filter.mp h).1
    by_cases d : q∣f i
    · simp only [d,true_and,filter_insert,if_true,card_insert_of_notMem ip]
      have ex : (∃j∈s,q∣f j) ↔ 0<(s.filter (fun j => q∣f j)).card := by simp [card_pos,Finset.Nonempty]
      rw [ex]
      omega
    · simp [filter_insert,d]


omit [DecidableEq ι] in
/-- Distinct positive integers bounded by N have product dividing N!. -/
theorem distinct_product_dvd_factorial {s : Finset ι} {g : ι → ℕ} {N : ℕ}
    (one : ∀i∈s,0<g i) (bound : ∀i∈s,g i≤N) (inj : Set.InjOn g (s : Set ι)) :
    (∏i∈s,g i)∣N.factorial := by
  let f := fun i => g i-1
  have fj : Set.InjOn f (s : Set ι) := by
    intro x hx y hy eq
    apply inj hx hy
    have a := one x hx
    have b := one y hy
    dsimp [f] at eq
    omega
  have sub : s.image f ⊆ range N := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have h := bound i hi
    have hp := one i hi
    exact mem_range.mpr (by dsimp [f];omega)
  have div := prod_dvd_prod_of_subset (s.image f) (range N) (fun j => j+1) sub
  rw [prod_image (fun x hx y hy eq => fj hx hy eq),←Nat.factorial_eq_prod_range_add_one] at div
  have eq : (∏i∈s,(f i+1))=∏i∈s,g i := prod_congr rfl fun i hi => Nat.sub_add_cancel (one i hi)
  rw [eq] at div
  exact div

/-- An interval version of Farhi's product-to-lcm divisibility. For any
subset of [A,A+H], every surplus valuation divides H!, independently of A. -/
theorem interval_excess_dvd_factorial {s : Finset ℕ} {A H : ℕ}
    (positive : ∀x∈s,0<x) (low : ∀x∈s,A≤x) (high : ∀x∈s,x≤A+H) :
    excess s id ∣ H.factorial := by
  classical
  by_cases nonempty : s.Nonempty
  · have nz : ∀x∈s,id x≠0 := fun x hx => (positive x hx).ne'
    have excnz : excess s id≠0 := fun h => by
      have e := excess_mul_lcm s id
      rw [h,zero_mul] at e
      exact (prod_ne_zero_iff.mpr nz) e.symm
    apply (Nat.factorization_prime_le_iff_dvd excnz H.factorial_ne_zero).mp
    intro q pq
    obtain ⟨j,hj,largest⟩ := exists_mem_eq_sup s nonempty (fun x : ℕ => x.factorization q)
    have lj := low j hj
    have hjH := high j hj
    let L := s.filter (fun x => x<j)
    let R := s.filter (fun x => j<x)
    have dp (x : ℕ) (hx : x∈s) : q^(x.factorization q)∣j := by
      apply (pq.pow_dvd_iff_le_factorization (positive j hj).ne').mpr
      rw [←largest]
      exact le_sup (f:=fun x : ℕ => x.factorization q) hx
    have own (x : ℕ) : q^(x.factorization q)∣x := Nat.ordProj_dvd x q
    have leftDiv : (∏x∈L,q^(x.factorization q)) ∣ (j-A).factorial := by
      refine (prod_dvd_prod_of_dvd _ (fun x => j-x) (fun x hx => Nat.dvd_sub (dp x (mem_filter.mp hx).1) (own x))).trans ?_
      apply distinct_product_dvd_factorial
      · intro x hx;have := (mem_filter.mp hx).2;omega
      · intro x hx;have := low x (mem_filter.mp hx).1;omega
      · intro x hx y hy eq
        have a := (mem_filter.mp hx).2
        have b := (mem_filter.mp hy).2
        change j-x = j-y at eq
        omega
    have rightDiv : (∏x∈R,q^(x.factorization q)) ∣ (A+H-j).factorial := by
      refine (prod_dvd_prod_of_dvd _ (fun x => x-j) (fun x hx => Nat.dvd_sub (own x) (dp x (mem_filter.mp hx).1))).trans ?_
      apply distinct_product_dvd_factorial
      · intro x hx;have := (mem_filter.mp hx).2;omega
      · intro x hx;have := high x (mem_filter.mp hx).1;omega
      · intro x hx y hy eq
        have a := (mem_filter.mp hx).2
        have b := (mem_filter.mp hy).2
        change x-j = y-j at eq
        omega
    have union : L∪R=s.erase j := by
      ext x
      by_cases member : x∈s
      · simp only [L,R,mem_union,mem_filter,mem_erase,member,true_and,and_true]
        omega
      · simp [L,R,member]
    have dis : Disjoint L R := disjoint_left.mpr (fun x hx hy => (not_lt_of_gt (mem_filter.mp hx).2) (mem_filter.mp hy).2)
    have all := (Nat.mul_dvd_mul leftDiv rightDiv).trans (Nat.factorial_mul_factorial_dvd_factorial_add _ _)
    rw [show (j-A)+(A+H-j)=H by omega,←prod_union dis,union,prod_pow_eq_pow_sum] at all
    rw [valuation_excess nz]
    simp only [id_eq] at *
    rw [largest]
    have sum := add_sum_erase s (fun x : ℕ => x.factorization q) hj
    change j.factorization q + ∑x∈s.erase j,x.factorization q = _ at sum
    have sub : (∑x∈s,x.factorization q)-j.factorization q = ∑x∈s.erase j,x.factorization q := by omega
    change (∑x∈s,x.factorization q)-j.factorization q ≤ _
    rw [sub]
    exact (pq.pow_dvd_iff_le_factorization H.factorial_ne_zero).mp all
  · rw [not_nonempty_iff_eq_empty.mp nonempty]
    simp [excess]
def simpleRows (n : ℕ) := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
def externalFactor (n : ℕ) := ∏p∈n.primeFactors \ simpleRows n,(1+p^n.factorization p)

theorem separated_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    externalFactor n * (∏p∈simpleRows n,(p+1)) = 2*n := by
  obtain ⟨hp,balance⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hp.ne'] at balance
  have part := prod_sdiff (s₂:=n.primeFactors) (f:=fun p => 1+p^n.factorization p)
    (show simpleRows n ⊆ n.primeFactors from filter_subset _ _)
  have simpRow : (∏p∈simpleRows n,(1+p^n.factorization p)) = ∏p∈simpleRows n,(p+1) :=
    prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2.2,pow_one,add_comm]
  simpa only [externalFactor,simpRow] using part.trans balance

theorem pure_iff_no_external {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pq : q.Prime) (q2 : q≠2) :
    (n.factorization q = ∑p∈(simpleRows n).filter (fun p => q∣p+1),(p+1).factorization q) ↔
    ¬q∣externalFactor n := by
  let S := simpleRows n
  let U := externalFactor n
  have unz : U≠0 := prod_ne_zero_iff.mpr (fun p hp => by dsimp; positivity)
  have pnz : (∏p∈S,(p+1))≠0 := prod_ne_zero_iff.mpr (fun p hp => by omega)
  have e := congrArg (fun x : ℕ => x.factorization q) (separated_product hn)
  change (U*(∏p∈S,(p+1))).factorization q=(2*n).factorization q at e
  have nd : ¬q∣2 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp h)
  rw [Nat.factorization_mul unz pnz,Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nd,zero_add,Nat.factorization_prod (fun p _ => Nat.succ_ne_zero p),
    Finsupp.finsetSum_apply] at e
  change U.factorization q+(∑p∈S,(p+1).factorization q)=n.factorization q at e
  have filterSum : (∑p∈S.filter (fun p => q∣p+1),(p+1).factorization q) = ∑p∈S,(p+1).factorization q := by
    refine sum_subset (filter_subset _ _) (fun p hp outside => ?_)
    exact Nat.factorization_eq_zero_of_not_dvd (fun hd => outside (mem_filter.mpr ⟨hp,hd⟩))
  change (n.factorization q = ∑p∈S.filter (fun p => q∣p+1),(p+1).factorization q) ↔ ¬q∣U
  rw [filterSum]
  constructor
  · intro equality d
    have := pq.factorization_pos_of_dvd unz d
    omega
  · intro outside
    rw [Nat.factorization_eq_zero_of_not_dvd outside,zero_add] at e
    exact e.symm

theorem ordered_rows {n q : ℕ} (pq : q.Prime) (large : 5≤q)
    (double : 2≤((simpleRows n).filter (fun p => q∣p+1)).card) :
    ∃a∈simpleRows n, ∃b∈simpleRows n, a<b ∧ 2*q∣a+1 ∧ 2*q∣b+1 ∧ 4*q≤b+1 := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1<((simpleRows n).filter (fun p => q∣p+1)).card by omega)
  obtain ⟨ha,da⟩ := mem_filter.mp ha
  obtain ⟨hb,db⟩ := mem_filter.mp hb
  have pair : ∃u∈simpleRows n, ∃v∈simpleRows n, u<v ∧ q∣u+1 ∧ q∣v+1 := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨a,ha,b,hb,lt,da,db⟩
    · exact ⟨b,hb,a,ha,gt,db,da⟩
  obtain ⟨a,ha,b,hb,lt,da,db⟩ := pair
  have even_donor (x : ℕ) (hx : x∈simpleRows n) (hd : q∣x+1) : 2*q∣x+1 := by
    obtain ⟨hp,x2,_⟩ := mem_filter.mp hx
    have ox := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two x2
    have cop := (Nat.coprime_primes Nat.prime_two pq).mpr (by omega)
    apply cop.mul_dvd_of_dvd_of_dvd _ hd
    exact Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp ox;omega)
  have ea := even_donor a ha da
  have eb := even_donor b hb db
  obtain ⟨u,hu⟩ := ea
  obtain ⟨v,hv⟩ := eb
  have uv : u<v := by by_contra! bad; have := Nat.mul_le_mul_left (2*q) bad;omega
  have up : 0<u := by
    by_contra! bad
    have uz : u=0 := by omega
    rw [uz,mul_zero] at hu
    omega
  have h := Nat.mul_le_mul_left (2*q) (by omega : 2≤v)
  exact ⟨a,ha,b,hb,lt,⟨u,hu⟩,⟨v,hv⟩,by nlinarith⟩

def targetPrimes (n : ℕ) : Finset ℕ :=
  let S := simpleRows n
  let R := n.primeFactors.filter (fun q => q≠2 ∧ n.factorization q≠1)
  R.filter (fun q => 5≤q ∧ 2≤n.factorization q ∧ 2≤(S.filter (fun p => q∣p+1)).card ∧
    (S.filter (fun p => q∣p+1)).card≤n.factorization q ∧
    n.factorization q = ∑p∈S.filter (fun p => q∣p+1),(p+1).factorization q ∧
    ∃a∈S, ∃b∈S, a<b ∧ 2*q∣a+1 ∧ 2*q∣b+1 ∧ 4*q≤b+1)

theorem exact_support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    targetPrimes n = (excess (simpleRows n) (fun p => p+1)).primeFactors.filter
      (fun q => 5≤q ∧ ¬q∣externalFactor n) := by
  let S := simpleRows n
  let f := fun (p : ℕ) => p+1
  have nz : ∀p∈S,f p≠0 := fun p _ => Nat.succ_ne_zero p
  have dn : excess S f≠0 := fun h => by
    have k := excess_mul_lcm S f
    rw [h,zero_mul] at k
    exact (prod_ne_zero_iff.mpr nz) k.symm
  ext q
  constructor
  · intro h
    obtain ⟨hq,large,_,double,_,saturated,_⟩ := mem_filter.mp h
    obtain ⟨member,q2,_⟩ := mem_filter.mp hq
    have pq := Nat.prime_of_mem_primeFactors member
    have ex := (pure_iff_no_external hn pq q2).mp saturated
    have col := (prime_dvd_excess_iff (s:=S) (f:=f) nz pq).mpr double
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pq,col,dn⟩,large,ex⟩
  · intro h
    obtain ⟨hq,large,ext⟩ := mem_filter.mp h
    obtain ⟨pq,dvd,_⟩ := Nat.mem_primeFactors.mp hq
    have double := (prime_dvd_excess_iff (s:=S) (f:=f) nz pq).mp dvd
    have sat := (pure_iff_no_external hn pq (by omega)).mpr ext
    have count : (S.filter (fun p => q∣p+1)).card≤n.factorization q := by
      rw [sat]
      calc
        _ = ∑_p∈S.filter (fun p => q∣p+1),1 := by simp
        _ ≤ _ := sum_le_sum fun p hp =>
          (pq.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp (mem_filter.mp hp).2
    have two : 2≤n.factorization q := double.trans count
    have mem := Nat.mem_primeFactors.mpr ⟨pq,Nat.dvd_of_factorization_pos (by omega : n.factorization q≠0),hn.2.ne'⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem,by omega,by omega⟩,large,two,double,count,sat,ordered_rows pq large double⟩

def suppliers (n q : ℕ) := (simpleRows n).filter (fun p => q∣p+1)
def largestDonation (n q : ℕ) := (suppliers n q).sup (fun p => (p+1).factorization q)

/-- After removing the largest donation to a fully supplied q, the whole
remaining q-power divides H! whenever the half-shifts of its own donors
fit inside an interval of length H. The interval may depend on q. -/
theorem packet_excess_dvd_factorial {n q A H : ℕ} (hq : q∈targetPrimes n)
    (span : ∀p∈suppliers n q,A≤(p+1)/2 ∧ (p+1)/2≤A+H) :
    q^(n.factorization q - largestDonation n q)∣H.factorial := by
  obtain ⟨hr,large,_,_,_,sat,_⟩ := mem_filter.mp hq
  have pr := Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1
  let T := suppliers n q
  let g := fun (p : ℕ) => (p+1)/2
  have decom (p : ℕ) (hp : p∈T) : p+1=2*g p := by
    obtain ⟨pf,p2,_⟩ := mem_filter.mp (mem_filter.mp hp).1
    have odd := (Nat.prime_of_mem_primeFactors pf).odd_of_ne_two p2
    have hpodd := Nat.odd_iff.mp odd
    dsimp [g]
    omega
  have pos (p : ℕ) (hp : p∈T) : 0<g p := by
    have := decom p hp
    omega
  have inj : Set.InjOn g (T : Set ℕ) := by
    intro p hp r hr eq
    have a := decom p hp
    have b := decom r hr
    omega
  have nd : ¬q∣2 := fun h => by have := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h;omega
  have vf (p : ℕ) (hp : p∈T) : (p+1).factorization q=(g p).factorization q := by
    rw [decom p hp,Nat.factorization_mul (by decide) (pos p hp).ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
  let Y := T.image g
  have yn (x : ℕ) (hx : x∈Y) : 0<x := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact pos p hp
  have bounds (x : ℕ) (hx : x∈Y) : A≤x ∧ x≤A+H := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact span p hp
  have d := interval_excess_dvd_factorial yn (fun x hx => (bounds x hx).1) (fun x hx => (bounds x hx).2)
  have vp := valuation_excess (s:=Y) (f:=id) (fun x hx => (yn x hx).ne') q
  simp only [id_eq] at vp
  have sum : (∑x∈Y,x.factorization q) = n.factorization q := by
    rw [sat]
    dsimp only [Y]
    rw [sum_image (fun p hp r hr eq => inj hp hr eq)]
    exact sum_congr rfl fun p hp => (vf p hp).symm
  have maximum : Y.sup (fun x => x.factorization q) = largestDonation n q := by
    dsimp only [Y,largestDonation]
    rw [sup_image]
    exact sup_congr rfl fun p hp => (vf p hp).symm
  rw [sum,maximum] at vp
  rw [←vp]
  exact (Nat.ordProj_dvd (excess Y id) q).trans d

/-- All such residual packets simultaneously fit inside the same factorial,
even when each target's donors have a different interval. -/
theorem joint_packet_dvd_factorial {n H : ℕ} {Q : Finset ℕ} (sub : Q⊆targetPrimes n)
    (span : ∀q∈Q,∃A : ℕ,∀p∈suppliers n q,A≤(p+1)/2 ∧ (p+1)/2≤A+H) :
    (∏q∈Q,q^(n.factorization q-largestDonation n q))∣H.factorial := by
  have pr (q : ℕ) (hq : q∈Q) : q.Prime :=
    Nat.prime_of_mem_primeFactors (mem_filter.mp (mem_filter.mp (sub hq)).1).1
  apply prod_dvd_of_isRelPrime
  · intro q hq r hr ne
    exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes (pr q hq) (pr r hr)).mpr ne).pow _ _)
  · intro q hq
    obtain ⟨A,hA⟩ := span q hq
    exact packet_excess_dvd_factorial (sub hq) hA

/-- Passing to the integer cofactors (p+1)/(2q) removes one q from each donor.
After also discarding its largest donation, all remaining q-powers fit in
the factorial of the cofactor diameter. -/
theorem normalized_packet_dvd_factorial {n q A H : ℕ} (hq : q∈targetPrimes n)
    (span : ∀p∈suppliers n q,A≤(p+1)/(2*q) ∧ (p+1)/(2*q)≤A+H) :
    q^(n.factorization q-largestDonation n q-((suppliers n q).card-1))∣H.factorial := by
  obtain ⟨hr,large,_,double,_,sat,_⟩ := mem_filter.mp hq
  have pq := Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1
  let T := suppliers n q
  let g := fun (p : ℕ) => (p+1)/(2*q)
  have nzq : q≠2 := by omega
  have nd : ¬q∣2 := fun d => nzq ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp d)
  have decom (p : ℕ) (hp : p∈T) : p+1=2*q*g p := by
    obtain ⟨hs,qd⟩ := mem_filter.mp hp
    obtain ⟨pf,p2,_⟩ := mem_filter.mp hs
    have odd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors pf).odd_of_ne_two p2)
    have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hd := ((Nat.coprime_primes Nat.prime_two pq).mpr nzq.symm).mul_dvd_of_dvd_of_dvd even qd
    exact (Nat.mul_div_cancel' hd).symm
  have pos (p : ℕ) (hp : p∈T) : 0<g p := by
    have d := decom p hp
    by_contra! bad
    have z : g p=0 := by omega
    rw [z,mul_zero] at d
    omega
  have inj : Set.InjOn g (T : Set ℕ) := by
    intro p hp r hr eq
    have a := decom p hp
    have b := decom r hr
    rw [eq] at a
    omega
  have vf (p : ℕ) (hp : p∈T) : (p+1).factorization q = 1+(g p).factorization q := by
    rw [decom p hp,Nat.factorization_mul (mul_ne_zero (by decide) pq.ne_zero) (pos p hp).ne',
      Nat.factorization_mul (by decide) pq.ne_zero,Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nd,pq.factorization_self,zero_add]
  let Y := T.image g
  have yn (x) (hx : x∈Y) : 0<x := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact pos p hp
  have bounds (x) (hx : x∈Y) : A≤x ∧ x≤A+H := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact span p hp
  have d := interval_excess_dvd_factorial yn (fun x hx => (bounds x hx).1) (fun x hx => (bounds x hx).2)
  have vp := valuation_excess (s:=Y) (f:=id) (fun x hx => (yn x hx).ne') q
  simp only [id_eq] at vp
  have sm : n.factorization q=T.card+∑x∈Y,x.factorization q := by
    rw [sat]
    dsimp only [Y]
    rw [sum_image (fun p hp r hr eq => inj hp hr eq)]
    calc
      _ = ∑p∈T,(1+(g p).factorization q) := sum_congr rfl vf
      _ = _ := by rw [sum_add_distrib];simp
  have positiveCard : 0<T.card := by change 2≤T.card at double; omega
  have mx : largestDonation n q=1+Y.sup (fun x => x.factorization q) := by
    dsimp only [Y,largestDonation]
    rw [sup_image]
    apply le_antisymm
    · apply Finset.sup_le
      intro p hp
      rw [vf p hp]
      exact Nat.add_le_add_left (le_sup (f:=fun p => (g p).factorization q) hp) 1
    · obtain ⟨p,hp,hbig⟩ := exists_mem_eq_sup T (card_pos.mp positiveCard) (fun p => (g p).factorization q)
      change 1+T.sup (fun p => (g p).factorization q) ≤ T.sup (fun p => (p+1).factorization q)
      rw [hbig,←vf p hp]
      exact le_sup (f:=fun p : ℕ => (p+1).factorization q) hp
  have calcExp : n.factorization q-largestDonation n q-(T.card-1) = (excess Y id).factorization q := by omega
  rw [show suppliers n q=T from rfl,calcExp]
  exact (Nat.ordProj_dvd (excess Y id) q).trans d

/-- Every donor other than the largest one contributes at least one copy. -/
theorem baseline {n q : ℕ} (hq : q∈targetPrimes n) :
    largestDonation n q+((suppliers n q).card-1) ≤ n.factorization q := by
  obtain ⟨hr,_,_,double,_,sat,_⟩ := mem_filter.mp hq
  have pq := Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1
  let T := suppliers n q
  have ht : T.Nonempty := card_pos.mp (by change 2≤T.card at double;omega)
  obtain ⟨j,hj,maxi⟩ := exists_mem_eq_sup T ht (fun p => (p+1).factorization q)
  have c := card_erase_add_one hj
  have small : (T.erase j).card ≤ ∑p∈T.erase j,(p+1).factorization q := by
    calc
      _ = ∑_p∈T.erase j,1 := by simp
      _ ≤ _ := sum_le_sum fun p hp => (pq.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp
        (mem_filter.mp (mem_of_mem_erase hp)).2
  have d := add_sum_erase T (fun p : ℕ => (p+1).factorization q) hj
  change n.factorization q=∑p∈T,(p+1).factorization q at sat
  change (T.sup (fun p => (p+1).factorization q))+(T.card-1)≤_
  rw [maxi]
  omega

/-- Above the normalized donor diameter the valuation contains no excess
beyond one copy from each donor except the largest one. -/
theorem normalized_exact_above_width {n q A H : ℕ} (hq : q∈targetPrimes n) (big : H<q)
    (span : ∀p∈suppliers n q,A≤(p+1)/(2*q) ∧ (p+1)/(2*q)≤A+H) :
    n.factorization q=largestDonation n q+((suppliers n q).card-1) := by
  obtain ⟨hr,_,_,_,_,_,_⟩ := mem_filter.mp hq
  have pq := Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1
  have d := normalized_packet_dvd_factorial hq span
  have lower := baseline hq
  by_contra bad
  have pos : n.factorization q-largestDonation n q-((suppliers n q).card-1)≠0 := by omega
  exact (not_le.mpr big) (pq.dvd_factorial.mp ((dvd_pow_self q pos).trans d))

end OMA.SupplierOverlap

#print axioms OMA.SupplierOverlap.excess_union
#print axioms OMA.SupplierOverlap.valuation_excess
#print axioms OMA.SupplierOverlap.exact_support
#print axioms OMA.SupplierOverlap.interval_excess_dvd_factorial
#print axioms OMA.SupplierOverlap.joint_packet_dvd_factorial
#print axioms OMA.SupplierOverlap.normalized_packet_dvd_factorial
#print axioms OMA.SupplierOverlap.normalized_exact_above_width
