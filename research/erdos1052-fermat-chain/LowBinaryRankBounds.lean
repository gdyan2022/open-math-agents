import LowIndexTwenty
import BinaryPrimePowerMultipliers
import Mathlib.NumberTheory.Multiplicity

/-! In the low binary-index branch the partition gives an exact
factorization after restoring the two repeated prime powers. The
binary component uses exactly one copy of 65537. -/
namespace FermatBinaryPartitionExact
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatOddSources

private theorem rebuild {n d : ℕ} (nz : n≠0) (dz : d≠0) (div : d∣n) :
    n=d*∏p∈n.primeFactors,p^(n.factorization p-d.factorization p) := by
  let k:=n/d
  have kp : 0 < k := Nat.div_pos (Nat.le_of_dvd nz.bot_lt div) dz.bot_lt
  have kn : k∣n := Nat.div_dvd_of_dvd div
  have all : k.primeFactors⊆n.primeFactors := Nat.primeFactors_mono kn nz
  have expand : k=∏p∈n.primeFactors,p^k.factorization p := by
    calc k = ∏p∈k.primeFactors,p^k.factorization p := Nat.prod_primeFactors_pow_factorization kp.ne'
         _ = _ := prod_subset all (fun p _ missing=>by
           have z : k.factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using missing)
           rw [z,pow_zero])
  have sum : ∀p,k.factorization p=n.factorization p-d.factorization p := fun p=>by
    rw [show k=n/d from rfl,Nat.factorization_div div,Finsupp.tsub_apply]
  calc n=d*k := (Nat.mul_div_cancel' div).symm
       _ = _ := congrArg (d*·) (expand.trans (prod_congr rfl (fun p _=>congrArg (p^·) (sum p))))

theorem fixed {n y m : ℕ} (h : Branch n y m) : (seed n).factorization 65537=1 := by
  have pf := ((h.repeats 65537).mp (by simp)).1
  let _ : Fact (Nat.Prime 65537) := ⟨pf⟩
  have eq : 2^n.factorization 2=65536^m := by rw [h.exponent,pow_mul]; rfl
  have lte := padicValNat.pow_add_pow (x:=65536) (y:=1) (by decide : Odd 65537)
    (by decide : 65537∣65536+1) (by decide : ¬65537∣65536) (n:=m) h.odd
  have zm : padicValNat 65537 m=0 := by
    rw [←Nat.factorization_def _ pf]
    exact Nat.factorization_eq_zero_of_not_dvd (FermatExceptionalBase.no65537 h)
  rw [one_pow,zm,add_zero,show (65536:ℕ)+1=65537 by decide,padicValNat.self pf.one_lt] at lte
  rw [seed,eq,Nat.factorization_def _ pf]
  exact lte

private theorem arrange (d a z y r k : ℕ) :
    d*(a*(z*(y*(r*k))))=a*d*k*r*z*y := by ac_rfl

theorem exact_product {n y m : ℕ} (h : Branch n y m) (ne : y≠65537) :
    n=2^n.factorization 2*seed n*coreProduct*(∏p∈remainder n y,p)*
      65537^(n.factorization 65537-1)*y^(n.factorization y-(seed n).factorization y) := by
  let P:=ordinary n {65537,y}
  let f (p : ℕ):=p^(n.factorization p-(seed n).factorization p)
  have sd : seed n∣n := (dvd_mul_left (seed n) (2^n.factorization 2)).trans
    ((dvd_mul_right _ coreProduct).trans ((dvd_mul_right _ (∏p∈remainder n y,p)).trans (divisor h)))
  have seedpos : 0 < seed n := Nat.succ_pos _
  have nd : ¬2∣seed n := by
    have ap := Nat.prime_two.factorization_pos_of_dvd h.perfect.2.ne' (Nat.dvd_of_mem_primeFactors (binary h))
    have dv := dvd_pow_self 2 ap.ne'
    unfold seed
    omega
  have primeRep (p : ℕ) (hp : p∈({65537,y}:Finset ℕ)) : p∈n.primeFactors := by
    obtain ⟨pp,_,sq⟩ := (h.repeats p).mp hp
    exact Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p (by decide : 2≠0)).trans sq,h.perfect.2.ne'⟩
  have regular (p : ℕ) (hp : p∈P) : n.factorization p=1 := by
    have miss := (mem_filter.mp hp).2
    exact simple h (mem_of_mem_erase (mem_filter.mp hp).1) (prime hp).2
      (fun e=>miss (by simp [e])) (fun e=>miss (by simp [e]))
  have free (p : ℕ) (hp : p∈P) (miss : ¬p∣seed n) : f p=p := by
    simp only [f,regular p hp,Nat.factorization_eq_zero_of_not_dvd miss,Nat.sub_zero,pow_one]
  have used (p : ℕ) (hp : p∈P) (div : p∣seed n) : f p=1 := by
    have pos := (prime hp).1.factorization_pos_of_dvd seedpos.ne' div
    simp only [f,regular p hp,Nat.sub_eq_zero_of_le pos,pow_zero]
  have rootsOne : (∏p∈roots n y,f p)=1 := prod_eq_one (fun p hp=>
    used p (mem_sdiff.mp (mem_filter.mp hp).1).1 (mem_filter.mp hp).2)
  have remains : (∏p∈remainder n y,f p)=∏p∈remainder n y,p := prod_congr rfl (fun p hp=>
    free p (mem_sdiff.mp (mem_filter.mp hp).1).1 (mem_filter.mp hp).2)
  have coreEq : (∏p∈core,f p)=coreProduct := prod_congr rfl (fun p hp=>free p (base h hp) (base_free h hp))
  have parts := prod_filter_mul_prod_filter_not (outside n y) (fun p=>p∣seed n) f
  change (∏p∈roots n y,f p)*(∏p∈remainder n y,f p)=∏p∈outside n y,f p at parts
  rw [rootsOne,one_mul,remains] at parts
  have regularProd := prod_sdiff (f:=f) (base h)
  change (∏p∈outside n y,f p)*(∏p∈core,f p)=∏p∈P,f p at regularProd
  rw [←parts,coreEq] at regularProd
  have outsideY : y∉P := fun hp=>(mem_filter.mp hp).2 (by simp)
  have outsideZ : 65537∉insert y P := fun m=>(mem_insert.mp m).elim (fun e=>ne e.symm) (fun hp=>(mem_filter.mp hp).2 (by simp))
  have yd := ((h.repeats y).mp (by simp)).2.1
  have outsideTwo : 2∉insert 65537 (insert y P) := by
    intro m
    simp only [mem_insert] at m
    rcases m with e|e|mp
    · omega
    · exact yd e.symm
    · exact (prime mp).2 rfl
  have cover : n.primeFactors=insert 2 (insert 65537 (insert y P)) := by
    ext p
    constructor
    · intro mp
      by_cases t : p=2
      · simp [t]
      by_cases z : p=65537
      · simp [z]
      by_cases u : p=y
      · simp [u]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_filter.mpr ⟨mem_erase.mpr ⟨t,mp⟩,by simp [z,u]⟩)))
    · intro mp
      simp only [mem_insert] at mp
      rcases mp with e|e|e|mp
      · exact e ▸ binary h
      · exact e ▸ primeRep _ (by simp)
      · exact e ▸ primeRep _ (by simp)
      · exact mem_of_mem_erase (mem_filter.mp mp).1
  have complete := rebuild h.perfect.2.ne' seedpos.ne' sd
  change n=seed n*(∏p∈n.primeFactors,f p) at complete
  rw [cover,prod_insert outsideTwo,prod_insert outsideZ,prod_insert outsideY,←regularProd] at complete
  simp only [f,Nat.factorization_eq_zero_of_not_dvd nd,Nat.sub_zero,fixed h] at complete
  exact complete.trans (arrange _ _ _ _ _ _)

end FermatBinaryPartitionExact

/- A parameterized small-component product for an exact abundance
factorization. Neither the labels nor the weights need to be ordered. -/
namespace UnitarySelectedComponents
open Finset FermatAdaptiveSeparation

private theorem next_set {ι : Type*} [DecidableEq ι] (U T : Finset ι) (v : ι) :
    U\insert v T=(U\T).erase v := by
  ext p
  simp only [mem_sdiff,mem_insert,mem_erase]
  tauto

private theorem exponent (L k : ℕ) : (L*L^(2^k-1))*L^(2^k-1)=L^(2^(k+1)-1) := by
  rw [←pow_succ',←pow_add,pow_succ (2:ℕ)]
  congr 1
  have := Nat.two_pow_pos k
  omega

theorem select {ι : Type*} [DecidableEq ι] {U : Finset ι} {w : ι→ℕ} {N d D R : ℕ}
    (dp : 0 < d) (dc : d ≤ D) (size : U.card ≤ R) (pos : ∀p∈U,0 < w p)
    (eq : ratio N d*(∏p∈U,unit (w p))=2) (k : ℕ) (le : k ≤ U.card) :
    ∃T⊆U,T.card=k ∧ (∏p∈T,w p) ≤ (2*R*D)^(2^k-1) := by
  let L:=2*R*D
  suffices ∃T⊆U,T.card=k ∧ (∏p∈T,w p) ≤ L^(2^k-1) ∧
      ∃N',ratio N' (d*(∏p∈T,w p))*(∏p∈U\T,unit (w p))=2 by
    obtain ⟨T,sub,sz,pb,_⟩ := this
    exact ⟨T,sub,sz,pb⟩
  induction k with
  | zero =>
    exact ⟨∅,empty_subset _,by simp,by simp,N,by simpa using eq⟩
  | succ k ih =>
    obtain ⟨T,sub,sz,pb,N',rest⟩ := ih (by omega)
    let X:=U\T
    have cnt := card_sdiff_add_card_eq_card sub
    change X.card+T.card=U.card at cnt
    have positive := prod_pos (fun p mp=>pos p (sub mp))
    obtain ⟨v,mv,raw⟩ := UnitaryResidualComponents.first (Nat.mul_pos dp positive)
      (show X.card ≤ R by omega) (card_pos.mp (show 0 < X.card by omega))
      (fun p mp=>pos p (mem_sdiff.mp mp).1) rest
    have uv := (mem_sdiff.mp mv).1
    have vt := (mem_sdiff.mp mv).2
    have cost : w v ≤ L*L^(2^k-1) := by
      calc _ ≤ 2*R*(d*(∏p∈T,w p)) := raw
           _ ≤ 2*R*(D*L^(2^k-1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul dc pb)
           _ = _ := (Nat.mul_assoc _ _ _).symm
    refine ⟨insert v T,insert_subset uv sub,by rw [card_insert_of_notMem vt,sz],?_,N'*(w v+1),?_⟩
    · rw [prod_insert vt,←exponent]
      exact Nat.mul_le_mul cost pb
    · have rem : U\insert v T=X.erase v := next_set U T v
      rw [rem,prod_insert vt,show d*(w v*(∏p∈T,w p))=(d*(∏p∈T,w p))*w v by ac_rfl,
        ←join (Nat.mul_pos dp positive) (pos v uv),mul_assoc,mul_prod_erase X (fun p=>unit (w p)) mv]
      exact rest

end UnitarySelectedComponents

/- A two-point complement containing the binary component can omit
members of at most one of two disjoint ordinary classes. -/
namespace UnitaryTwoRemainder
open Finset

theorem covering {U T Q B R : Finset ℕ} {b : ℕ}
    (size : (U\T).card ≤ 2) (bin : b∈U\T) (bl : b∉B) (br : b∉R)
    (dis : Disjoint B R) (scope : ∀p∈B∪R,p∉Q → p∈U) : B⊆Q∪T ∨ R⊆Q∪T := by
  by_cases h : B⊆Q∪T
  · exact Or.inl h
  right
  by_contra bad
  obtain ⟨p,pb,pc⟩ := not_subset.mp h
  obtain ⟨q,qr,qc⟩ := not_subset.mp bad
  have pd := (not_or.mp (fun x=>pc (mem_union.mpr x)))
  have qd := (not_or.mp (fun x=>qc (mem_union.mpr x)))
  have mp := mem_sdiff.mpr ⟨scope p (mem_union_left R pb) pd.1,pd.2⟩
  have mq := mem_sdiff.mpr ⟨scope q (mem_union_right B qr) qd.1,qd.2⟩
  have sub : ({b,p,q}:Finset ℕ)⊆U\T := insert_subset bin (insert_subset mp (singleton_subset_iff.mpr mq))
  have bp : b≠p := fun e=>bl (e ▸ pb)
  have bq : b≠q := fun e=>br (e ▸ qr)
  have pq : p≠q := fun e=>disjoint_left.mp dis (e ▸ pb) qr
  have three : ({b,p,q}:Finset ℕ).card=3 := by simp [bp,bq,pq]
  have := card_le_card sub
  omega

theorem product {H Q T : Finset ℕ} {w : ℕ→ℕ} (sub : H⊆Q∪T)
    (pp : ∀p∈Q,0 < p) (wp : ∀p∈T,0 < w p) (fix : ∀p∈H,w p=p) :
    (∏p∈H,p) ≤ (∏p∈Q,p)*(∏p∈T,w p) := by
  let A:=H.filter (fun p=>p∈Q)
  let B:=H.filter (fun p=>p∉Q)
  have aq : A⊆Q := fun _ m=>(mem_filter.mp m).2
  have bt : B⊆T := fun _ m=>(mem_union.mp (sub (mem_filter.mp m).1)).resolve_left (mem_filter.mp m).2
  have split := prod_filter_mul_prod_filter_not H (fun p=>p∈Q) (fun p=>p)
  change (∏p∈A,p)*(∏p∈B,p)=(∏p∈H,p) at split
  have eq : (∏p∈B,w p)=∏p∈B,p := prod_congr rfl (fun p mp=>fix _ (mem_filter.mp mp).1)
  rw [←split,←eq]
  exact Nat.mul_le_mul (Nat.le_of_dvd (prod_pos pp) (prod_dvd_prod_of_subset _ _ _ aq))
    (Nat.le_of_dvd (prod_pos wp) (prod_dvd_prod_of_subset _ _ _ bt))

end UnitaryTwoRemainder

/- Uniform lower bounds for both classes of ordinary primes in terms
of the total number of ordinary primes. -/
namespace FermatBinaryRankProducts
open Finset FermatBinaryPartition FermatBinaryPartitionProducts FermatK4MultiplierWindow
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933

theorem remainder_class {n y m : ℕ} (h : Branch n y m) (ne : y≠65537)
    (ey : Even (n.factorization y)) (ez : Even (n.factorization 65537)) :
    2^n.factorization 2 ≤ 2^((ordinary n {65537,y}).card+28)*(∏p∈remainder n y,p) := by
  let j:=(ordinary n {65537,y}).card
  let a:=n.factorization 2
  let b:=(roots n y).card
  let e:=∑p∈remainder n y,(p+1).factorization 2
  let M:=(2:ℕ)^(j+28)
  change 2^a ≤ M*(∏p∈remainder n y,p)
  have massEq := mass h ne ey ez
  change a=37+b+e at massEq
  have card := card_sdiff_add_card_eq_card (base h)
  have ck : core.card=10 := by decide +kernel
  change (outside n y).card+core.card=j at card
  have bs : b ≤ (outside n y).card := card_le_card (filter_subset _ _)
  have small : 2^e < 2*(∏p∈remainder n y,p) := by
    apply lt_of_le_of_lt _ (strict_product h ne)
    dsimp only [e]
    rw [←prod_pow_eq_pow_sum]
    exact prod_le_prod (fun _ _=>Nat.zero_le _) (fun p _=>Nat.le_of_dvd (Nat.succ_pos p) (Nat.ordProj_dvd (p+1) 2))
  calc 2^a = 2^(37+b)*2^e := by rw [massEq,pow_add]
       _ ≤ 2^(37+b)*(2*(∏p∈remainder n y,p)) := Nat.mul_le_mul_left _ small.le
       _ = 2^(37+b+1)*(∏p∈remainder n y,p) := by rw [pow_succ,Nat.mul_assoc]
       _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : 37+b+1 ≤ j+28))

theorem classes {n y m : ℕ} (h : Branch n y m) (ne : y≠65537)
    (ey : Even (n.factorization y)) (ez : Even (n.factorization 65537))
    (sf : Squarefree (seed n)) (count : 13 ≤ (ordinary n {65537,y}).card) :
    let U:=2^((ordinary n {65537,y}).card+28)
    2^n.factorization 2 ≤ U*(∏p∈roots n y,p) ∧ 2^n.factorization 2 ≤ U*(∏p∈remainder n y,p) := by
  let j:=(ordinary n {65537,y}).card
  let M:=(2:ℕ)^(j+28)
  change 13 ≤ j at count
  have yh := h.upper
  have yl := h.lower
  have pb := prod_pos (fun p (mp : p∈roots n y)=>(prime (mem_sdiff.mp (mem_filter.mp mp).1).1).1.pos)
  have cover := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide : 0<65537) (by omega : 0 < y)) pb)
    (root_cover h ne sf)
  have ylmt : 65537*y ≤ M := (show 65537*y ≤ 2^41 by omega).trans
    (Nat.pow_le_pow_right (by decide) (by omega : 41 ≤ j+28))
  exact ⟨(Nat.le_succ _).trans (cover.trans (Nat.mul_le_mul_right _ ylmt)),remainder_class h ne ey ez⟩

end FermatBinaryRankProducts

/- The binary exponent is controlled by the number of ordinary primes
through a single finite-product estimate whenever the binary component
is squarefree. The initial denominator and the three prefix primes
remain explicit. -/
namespace FermatBinaryRank
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933 FermatFourteenthActual FermatResidualActual

private theorem split_core (q r t : ℕ) : C q r t=core∪({q,r,t}:Finset ℕ) := by
  ext p
  simp only [C,mem_union,mem_insert,mem_singleton]
  tauto

private theorem split_outside (n y : ℕ) : roots n y∪remainder n y=outside n y := by
  ext p
  simp only [roots,remainder,mem_filter,mem_union]
  tauto

theorem parameter_ratio {n y m q r t loss N d : ℕ} (h : Branch n y m) (lp0 : 0 < loss)
    (dp : 0 < d) (rep : FermatAdaptiveSeparation.ratio (num q r t) (den q r t)=FermatAdaptiveSeparation.ratio N d)
    (classes : let M:=loss*2^((ordinary n {65537,y}).card+28)
      2^n.factorization 2 ≤ M*(∏p∈roots n y,p) ∧ 2^n.factorization 2 ≤ M*(∏p∈remainder n y,p))
    (qm : q∈ordinary n {65537,y}\core) (rm : r∈ordinary n {65537,y}\insert q core)
    (tm : t∈ordinary n {65537,y}\insert r (insert q core))
    (rank : 13 ≤ (ordinary n {65537,y}).card) :
    let j:=(ordinary n {65537,y}).card
    2^n.factorization 2 ≤ (loss*2^(j+28))*(q*r*t)*(2*(j-10)*d)^(2^(j-12)-1) := by
  let j:=(ordinary n {65537,y}).card
  let U:=rest n q r t
  let Q : Finset ℕ:={q,r,t}
  let B:=roots n y
  let R:=remainder n y
  let L:=2*(j-10)*d
  let M:=loss*(2:ℕ)^(j+28)
  let Z:=L^(2^(j-12)-1)
  change 13 ≤ j at rank
  change 2^n.factorization 2 ≤ M*(q*r*t)*Z
  obtain ⟨bin,card,pos,eq⟩ := prepare h.perfect (Nat.dvd_of_mem_primeFactors (binary h))
    h.repeats (base h) qm rm tm
  rw [rep] at eq
  change U.card+10 ≤ j at card
  have qp := (prime (mem_sdiff.mp qm).1).1.pos
  have rp := (prime (mem_sdiff.mp rm).1).1.pos
  have tp := (prime (mem_sdiff.mp tm).1).1.pos
  have lp : 0 < L := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) dp
  have cnt : U.card ≤ j-10 := by omega
  let k:=U.card-2
  have ksub : k ≤ U.card := Nat.sub_le _ _
  obtain ⟨T,sub,ct,pb⟩ := UnitarySelectedComponents.select dp (le_refl _) cnt pos eq k ksub
  have kcap : k ≤ j-12 := by dsimp [k]; omega
  have price : (∏p∈T,weight n p) ≤ Z := pb.trans
    (Nat.pow_le_pow_right lp (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2) kcap) 1))
  have positive : ∀p∈T,0 < weight n p := fun _ mp=>pos _ (sub mp)
  have mp : 0 < M*(q*r*t) := Nat.mul_pos (Nat.mul_pos lp0 (pow_pos (by decide) _)) (Nat.mul_pos (Nat.mul_pos qp rp) tp)
  by_cases hit : 2∈T
  · have below := Nat.le_of_dvd (prod_pos positive) (dvd_prod_of_mem (weight n) hit)
    exact (below.trans price).trans (Nat.le_mul_of_pos_left _ mp)
  have rem := card_sdiff_add_card_eq_card sub
  have small : (U\T).card ≤ 2 := by dsimp [k] at ct; omega
  have od (p : ℕ) (px : p∈B∪R) : p∈ordinary n {65537,y} := by
    change p∈roots n y∪remainder n y at px
    rw [split_outside] at px
    exact (mem_sdiff.mp px).1
  have any (p : ℕ) (px : p∈B∪R) : weight n p=p := by
    have po := od p px
    have out := (mem_filter.mp po).2
    have one := simple h (mem_of_mem_erase (mem_filter.mp po).1) (prime po).2
      (fun e=>out (by simp [e])) (fun e=>out (by simp [e]))
    simp only [weight,one,pow_one]
  have dis : Disjoint B R := disjoint_left.mpr (fun _ a b=>(mem_filter.mp b).2 (mem_filter.mp a).2)
  have reach (p : ℕ) (px : p∈B∪R) (no : p∉Q) : p∈U := by
    have pp := od p px
    change p∈roots n y∪remainder n y at px
    rw [split_outside] at px
    apply mem_sdiff.mpr
    exact ⟨mem_of_mem_erase (mem_filter.mp pp).1,fun c=>by
      rw [split_core] at c
      exact (mem_union.mp c).elim (mem_sdiff.mp px).2 no⟩
  have covers := UnitaryTwoRemainder.covering (Q:=Q) small (mem_sdiff.mpr ⟨bin,hit⟩)
    (fun a=>(prime (od 2 (mem_union_left R a))).2 rfl)
    (fun a=>(prime (od 2 (mem_union_right B a))).2 rfl) dis reach
  have rq : r≠q := fun e=>(mem_sdiff.mp rm).2 (mem_insert.mpr (Or.inl e))
  have tr : t≠r := fun e=>(mem_sdiff.mp tm).2 (mem_insert.mpr (Or.inl e))
  have tq : t≠q := fun e=>(mem_sdiff.mp tm).2 (mem_insert_of_mem (mem_insert.mpr (Or.inl e)))
  have qprod : (∏p∈Q,p)=q*r*t := by
    rw [show Q=({q,r,t}:Finset ℕ) from rfl,prod_insert (show q∉({r,t}:Finset ℕ) by simp [rq.symm,tq.symm]),
      prod_pair tr.symm,mul_assoc]
  have qpos (p : ℕ) (pm : p∈Q) : 0 < p := by
    simp only [Q,mem_insert,mem_singleton] at pm
    rcases pm with e|e|e <;> omega
  have sized (H : Finset ℕ) (subset : H⊆Q∪T) (reg : H⊆B∪R) : (∏p∈H,p) ≤ (q*r*t)*Z := by
    have bound := UnitaryTwoRemainder.product subset qpos positive (fun p hp=>any p (reg hp))
    rw [qprod] at bound
    exact bound.trans (Nat.mul_le_mul_left _ price)
  obtain ⟨ble,rle⟩ := classes
  rw [Nat.mul_assoc]
  rcases covers with bc|rc
  · exact ble.trans (Nat.mul_le_mul_left M (sized B bc subset_union_left))
  · exact rle.trans (Nat.mul_le_mul_left M (sized R rc subset_union_right))

theorem parameter_loss {n y m q r t loss : ℕ} (h : Branch n y m) (lp0 : 0 < loss)
    (classes : let M:=loss*2^((ordinary n {65537,y}).card+28)
      2^n.factorization 2 ≤ M*(∏p∈roots n y,p) ∧ 2^n.factorization 2 ≤ M*(∏p∈remainder n y,p))
    (qm : q∈ordinary n {65537,y}\core) (rm : r∈ordinary n {65537,y}\insert q core)
    (tm : t∈ordinary n {65537,y}\insert r (insert q core))
    (rank : 13 ≤ (ordinary n {65537,y}).card) :
    let j:=(ordinary n {65537,y}).card
    2^n.factorization 2 ≤ (loss*2^(j+28))*(q*r*t)*(2*(j-10)*den q r t)^(2^(j-12)-1) := by
  have qp := (prime (mem_sdiff.mp qm).1).1.pos
  have rp := (prime (mem_sdiff.mp rm).1).1.pos
  have tp := (prime (mem_sdiff.mp tm).1).1.pos
  have dp : 0 < den q r t := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0<34360432957) qp) rp) tp
  exact parameter_ratio h lp0 dp rfl classes qm rm tm rank

theorem parameter {n y m q r t : ℕ} (h : Branch n y m) (ne : y≠65537)
    (ey : Even (n.factorization y)) (ez : Even (n.factorization 65537)) (sf : Squarefree (seed n))
    (qm : q∈ordinary n {65537,y}\core) (rm : r∈ordinary n {65537,y}\insert q core)
    (tm : t∈ordinary n {65537,y}\insert r (insert q core))
    (rank : 13 ≤ (ordinary n {65537,y}).card) :
    let j:=(ordinary n {65537,y}).card
    2^n.factorization 2 ≤ 2^(j+28)*(q*r*t)*(2*(j-10)*den q r t)^(2^(j-12)-1) := by
  have both := FermatBinaryRankProducts.classes h ne ey ez sf rank
  simpa only [one_mul] using parameter_loss h (loss:=1) (by decide)
    (by simpa only [one_mul] using both) qm rm tm rank

end FermatBinaryRank

/- For a non-Wieferich prime, a repeated prime in b^a+1 contributes
exactly one more copy than its valuation in a. -/
namespace FermatBinaryRamification

theorem valuation {p a b:ℕ} (hp:p.Prime) (gt:2<p) (az:a≠0) (off:¬p∣b)
    (ordinary:¬b^(p-1)≡1 [MOD p^2]) (hit:p∣b^a+1) :
    (b^a+1).factorization p=1+a.factorization p := by
  let _ : Fact p.Prime:=⟨hp⟩
  let k:=a.factorization p
  let v:=a/p^k
  have split:v*p^k=a:=by simpa only [Nat.mul_comm] using Nat.ordProj_mul_ordCompl_eq_self a p
  have voff:¬p∣v:=Nat.not_dvd_ordCompl hp az
  have frob (x:ZMod p) (e:ℕ): x^(p^e)=x:=by
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
  have primitive:p∣b^v+1:=by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have zero:(((b^a+1:ℕ):ZMod p))=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hit
    rw [←split] at zero
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,pow_mul,frob] using zero
  have single:(b^v+1).factorization p=1:=by
    have pos:=hp.factorization_pos_of_dvd (by positivity : b^v+1≠0) primitive
    have bound:¬2≤(b^v+1).factorization p:=fun h=>ordinary
      (FermatBinaryLiftActual.wieferich_from_square hp gt voff off
        ((hp.pow_dvd_iff_le_factorization (by positivity : b^v+1≠0)).mpr h))
    omega
  have odd:=hp.odd_of_ne_two (by omega)
  have lte:=padicValNat.pow_add_pow odd primitive (fun d=>off (hp.dvd_of_dvd_pow d)) (odd.pow (n:=k))
  rw [←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,←Nat.factorization_def _ hp] at lte
  simpa only [one_pow,←pow_mul,split,single,Nat.factorization_pow_self hp] using lte

end FermatBinaryRamification

/- Decompose the binary component into its one Fermat-prime factor,
its partner contribution and the product of its ordinary roots. -/
namespace FermatBinaryRootLoss
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatOddSources EarlierPairArithmetic.FermatBand7933

theorem decomposition {n y m:ℕ} (h:Branch n y m) (ne:y≠65537) :
    seed n=65537*y^(seed n).factorization y*(∏p∈roots n y,p) := by
  let B:=roots n y
  have exp := h.exponent
  have om := h.odd.pos
  have nd : ¬2∣seed n := by
    have dvd := dvd_pow_self 2 (by omega : n.factorization 2≠0)
    unfold seed
    omega
  have two := binary h
  have free (p : ℕ) (hp : p∈B) : p≠65537 ∧ p≠y := by
    have out := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hp).1).1).2
    exact ⟨fun e=>out (by simp [e]),fun e=>out (by simp [e])⟩
  have yn : y∉B := fun m=>(free _ m).2 rfl
  have zn : 65537∉insert y B := fun m=>(mem_insert.mp m).elim (fun e=>ne e.symm) (fun v=>(free _ v).1 rfl)
  have cover : (seed n).primeFactors⊆insert 65537 (insert y B) := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have div := Nat.dvd_of_mem_primeFactors hp
    by_cases e : p=65537
    · simp [e]
    by_cases z : p=y
    · simp [z]
    have nt : p≠2 := fun t=>nd (t ▸ div)
    have mem := member h.perfect two pp nt (by simpa only [shift,seed,add_comm (1:ℕ)] using div)
    have ord : p∈ordinary n {65537,y} := mem_filter.mpr ⟨mem,by simp [e,z]⟩
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨ord,fun c=>base_free h c div⟩,div⟩))
  have nz:seed n≠0:=by unfold seed; positivity
  have div2:seed n∣2*n:=by
    rw [←total h.perfect]
    simpa only [seed,shift,add_comm] using dvd_prod_of_mem (shift n) two
  have sd:seed n∣n:=(Nat.prime_two.coprime_iff_not_dvd.mpr nd).symm.dvd_of_dvd_mul_left div2
  have every:∀p∈B,(seed n).factorization p=1:=by
    intro p hp
    have op:=(mem_sdiff.mp (mem_filter.mp hp).1).1
    have pp:=(prime op).1
    have pos:=pp.factorization_pos_of_dvd nz (mem_filter.mp hp).2
    have sn:=simple h (mem_of_mem_erase (mem_filter.mp op).1) (prime op).2 (free _ hp).2 (free _ hp).1
    have le: (seed n).factorization p ≤ n.factorization p :=
      (Nat.factorization_le_iff_dvd nz h.perfect.2.ne').mpr sd p
    omega
  have expand:seed n=∏p∈insert 65537 (insert y B),p^(seed n).factorization p:=calc
    _ = ∏p∈(seed n).primeFactors,p^(seed n).factorization p:=Nat.prod_primeFactors_pow_factorization nz
    _ = _ :=prod_subset cover (fun p _ miss=>by
      have z:(seed n).factorization p=0:=Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using miss)
      rw [z,pow_zero])
  rw [prod_insert zn,prod_insert yn,FermatBinaryPartitionExact.fixed h,pow_one,
      prod_congr rfl (fun p hp=>by rw [every p hp,pow_one]),←Nat.mul_assoc] at expand
  exact expand

theorem bound {n y m:ℕ} (h:Branch n y m) (ne:y≠65537)
    (test:∀p:ℕ,40423≤p → p<17000000 → 32∣p-1 → ¬(2^(p-1)≡1 [MOD p^2])) :
    seed n ≤ 65537*y*n.factorization 2*(∏p∈roots n y,p) := by
  let a:=n.factorization 2
  have exp:=h.exponent
  have pos:0<a:=by change 0<n.factorization 2; have :=h.odd.pos; omega
  have yp:=((h.repeats y).mp (by simp)).1
  have yl:=h.lower
  have power:y^(seed n).factorization y≤y*a:=by
    by_cases hit:y∣seed n
    · have p2:y≠2:=by omega
      have div:y∣2^(16*m)+1:=by simpa only [seed,exp] using hit
      have res:=FermatExceptionalBase.binary_residue yp p2 div
      have eq:=FermatBinaryRamification.valuation (a:=a) (b:=2) yp (by omega) pos.ne'
        (fun d=>by have :=Nat.le_of_dvd (by decide : 0<2) d; omega) (test y yl h.upper res) hit
      change (seed n).factorization y=1+a.factorization y at eq
      rw [eq,pow_add,pow_one]
      exact Nat.mul_le_mul_left y (Nat.le_of_dvd pos (Nat.ordProj_dvd a y))
    · rw [Nat.factorization_eq_zero_of_not_dvd hit,pow_zero]
      exact Nat.mul_pos (by omega) pos
  rw [decomposition h ne]
  exact Nat.mul_le_mul_right _ (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 65537 power)

end FermatBinaryRootLoss
