import LowIndexDenominator

/-! Separate the ordinary primes outside the ten-prime core according to
whether the binary component supplies them. Every ordinary binary root
has two-adic cost one. The binary component, its successor, the ordinary
core and the complementary ordinary product are pairwise coprime. -/
namespace FermatBinaryPartition
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatOddSources FermatK4MultiplierWindow
open FermatK4CutoffPrimes (binary)
open FermatAdaptiveSeparation (unit ratio)

def seed (n : ℕ) := 2^n.factorization 2+1
def outside (n y : ℕ) := ordinary n {65537,y}\core
def roots (n y : ℕ) := (outside n y).filter (fun p=>p∣seed n)
def remainder (n y : ℕ) := (outside n y).filter (fun p=>¬p∣seed n)
def coreProduct : ℕ := ∏p∈core,p

theorem base {n y m : ℕ} (h : Branch n y m) : core⊆ordinary n {65537,y} := by
  have yl := h.lower
  have big (r : ℕ) (hr : r∈({65537,y}:Finset ℕ)) : 25000 ≤ r := by
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with eq|eq <;> omega
  exact (FermatTwoEven7933.ordinary_data h.perfect h.repeats big h.known h.gap).1

theorem root_cost {n y m p : ℕ} (h : Branch n y m) (pm : p∈roots n y) :
    (p+1).factorization 2=1 := by
  have po := (mem_sdiff.mp (mem_filter.mp pm).1).1
  obtain ⟨pp,p2⟩ := prime po
  have div := (mem_filter.mp pm).2
  rw [seed,h.exponent] at div
  have congr := FermatExceptionalBase.binary_residue pp p2 div
  have lb := pp.two_le
  have double : 2∣p+1 := by omega
  have no : ¬4∣p+1 := by omega
  have lower := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) double
  have fail : ¬2 ≤ (p+1).factorization 2 := fun ge=>no
    ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr ge)
  omega

theorem mass {n y m : ℕ} (h : Branch n y m) (ne : y≠65537)
    (ey : Even (n.factorization y)) (ez : Even (n.factorization 65537)) :
    n.factorization 2=37+(roots n y).card+∑p∈remainder n y,(p+1).factorization 2 := by
  have total := FermatFourOutside.mass h.perfect (Nat.dvd_of_mem_primeFactors (binary h))
    ne.symm h.repeats ez ey (base h)
  have sums := sum_filter_add_sum_filter_not (outside n y) (fun p=>p∣seed n)
    (fun p=>(p+1).factorization 2)
  have eq : (∑p∈roots n y,(p+1).factorization 2)=(roots n y).card := by
    calc _ = ∑_p∈roots n y,1 := sum_congr rfl (fun _ mp=>root_cost h mp)
         _ = _ := by simp
  change (∑p∈roots n y,(p+1).factorization 2)+(∑p∈remainder n y,(p+1).factorization 2)=
    ∑p∈outside n y,(p+1).factorization 2 at sums
  change n.factorization 2=37+∑p∈outside n y,(p+1).factorization 2 at total
  rw [eq] at sums
  omega

theorem base_free {n y m p : ℕ} (h : Branch n y m) (mp : p∈core) : ¬p∣seed n := by
  intro pd
  obtain ⟨pp,nt⟩ := prime (base h mp)
  rw [seed,h.exponent] at pd
  have all : ∀p∈core,¬32∣p-1 := by decide +kernel
  exact all p mp (FermatExceptionalBase.binary_residue pp nt pd)

theorem divisor {n y m : ℕ} (h : Branch n y m) :
    2^n.factorization 2*seed n*coreProduct*(∏p∈remainder n y,p)∣n := by
  let U:=core∪remainder n y
  have sub : U⊆ordinary n {65537,y} := by
    intro p mp
    rcases mem_union.mp mp with c|r
    · exact base h c
    · exact (mem_sdiff.mp (mem_filter.mp r).1).1
  have miss (p : ℕ) (mp : p∈U) : ¬p∣seed n := by
    rcases mem_union.mp mp with c|r
    · exact base_free h c
    · exact (mem_filter.mp r).2
  have disj : Disjoint core (remainder n y) := disjoint_left.mpr
    (fun _ mc mr=>(mem_sdiff.mp (mem_filter.mp mr).1).2 mc)
  have pids : (∏p∈U,p)=coreProduct*(∏p∈remainder n y,p) := prod_union disj
  have Ua : U⊆n.primeFactors := fun _ hp=>mem_of_mem_erase (mem_filter.mp (sub hp)).1
  have Ud := (prod_dvd_prod_of_subset _ _ (fun p : ℕ=>p) Ua).trans (Nat.prod_primeFactors_dvd n)
  have Dc : (2:ℕ).Coprime (seed n) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    have ap := Nat.prime_two.factorization_pos_of_dvd h.perfect.2.ne' (Nat.dvd_of_mem_primeFactors (binary h))
    have dv := dvd_pow_self 2 ap.ne'
    unfold seed
    omega
  have dd : seed n∣n := by
    have inProd := dvd_prod_of_mem (shift n) (binary h)
    rw [total h.perfect] at inProd
    exact Dc.symm.dvd_of_dvd_mul_left (by simpa only [seed,shift,add_comm (1:ℕ)] using inProd)
  have cu : (∏p∈U,p).Coprime 2 := Nat.Coprime.prod_left (fun p hp=>
    (Nat.coprime_primes (prime (sub hp)).1 Nat.prime_two).mpr (prime (sub hp)).2)
  have cf : (∏p∈U,p).Coprime (seed n) := Nat.Coprime.prod_left (fun p hp=>
    (prime (sub hp)).1.coprime_iff_not_dvd.mpr (miss p hp))
  have cd := (Dc.pow_left (n.factorization 2)).mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n 2) dd
  have result := ((cu.pow_right (n.factorization 2)).mul_right cf).symm.mul_dvd_of_dvd_of_dvd cd Ud
  rw [pids,←Nat.mul_assoc] at result
  exact result

theorem strict_product {n y m : ℕ} (h : Branch n y m) (ne : y≠65537) :
    (∏p∈remainder n y,(p+1)) < 2*(∏p∈remainder n y,p) := by
  let R:=remainder n y
  have sub : R⊆ordinary n {65537,y} := fun _ hp=>(mem_sdiff.mp (mem_filter.mp hp).1).1
  have less := FermatFinitePrefix.below h.perfect (Nat.dvd_of_mem_primeFactors (binary h))
    h.repeats ne.symm sub
  unfold FermatFinitePrefix.oddPrefix at less
  let A:=ratio (FermatFinitePrefix.num R) (FermatFinitePrefix.den R)
  have a0 : 0≤A := by dsimp [A,ratio]; positivity
  have unit1 (p : ℕ) : 1≤unit p := le_add_of_nonneg_right (by positivity)
  have cap : A<2 := ((le_mul_of_one_le_right a0 (unit1 _)).trans
    (le_mul_of_one_le_right (mul_nonneg a0 ((by norm_num : (0:ℚ)≤1).trans (unit1 _))) (unit1 _))).trans_lt less
  have dp : 0<FermatFinitePrefix.den R := prod_pos (fun p mp=>(prime (sub mp)).1.pos)
  have raw := (div_lt_iff₀ (by exact_mod_cast dp : (0:ℚ)<FermatFinitePrefix.den R)).mp cap
  exact_mod_cast raw

theorem lower {n y m : ℕ} (h : Branch n y m) (ne : y≠65537)
    (ey : Even (n.factorization y)) (ez : Even (n.factorization 65537)) :
    2^(3*n.factorization 2+34-(roots n y).card) < n := by
  let a:=n.factorization 2
  let b:=(roots n y).card
  let e:=∑p∈remainder n y,(p+1).factorization 2
  let R:=∏p∈remainder n y,p
  have massEq := mass h ne ey ez
  change a=37+b+e at massEq
  have dy : 2^e ≤ ∏p∈remainder n y,(p+1) := by
    dsimp only [e]
    rw [←prod_pow_eq_pow_sum]
    exact prod_le_prod (fun _ _=>Nat.zero_le _) (fun p _=>Nat.le_of_dvd (Nat.succ_pos p) (Nat.ordProj_dvd (p+1) 2))
  have small : 2^e < 2*R := dy.trans_lt (strict_product h ne)
  have kn : 2^72 ≤ coreProduct := by decide +kernel
  have kp : 0 < coreProduct := (pow_pos (by decide : (0:ℕ)<2) 72).trans_le kn
  have ap : 0 < (2:ℕ)^a := pow_pos (by decide) _
  have sp : 0 < seed n := Nat.succ_pos _
  have big := Nat.le_of_dvd h.perfect.2 (divisor h)
  change 2^a*seed n*coreProduct*R ≤ n at big
  have prod : 2^(3*a+34-b)*2 < 2*n := by
    calc 2^(3*a+34-b)*2 = 2^((3*a+34-b)+1) := (pow_succ _ _).symm
         _ = 2^a*2^a*2^72*2^e := by
           rw [show 3*a+34-b+1=a+a+72+e by omega,pow_add,pow_add,pow_add]
         _ ≤ 2^a*seed n*coreProduct*2^e := Nat.mul_le_mul_right _ (Nat.mul_le_mul
           (Nat.mul_le_mul_left _ (Nat.le_succ (2^a))) kn)
         _ < 2^a*seed n*coreProduct*(2*R) := Nat.mul_lt_mul_of_pos_left small (Nat.mul_pos (Nat.mul_pos ap sp) kp)
         _ = 2*(2^a*seed n*coreProduct*R) := by ac_rfl
         _ ≤ _ := Nat.mul_le_mul_left _ big
  change 2^(3*a+34-b)<n
  omega

end FermatBinaryPartition

/- A squarefree binary component has no large contribution from either
repeated prime. When there are eighteen ordinary primes both sides of
the ordinary partition must therefore have very large products. -/
namespace FermatBinaryPartitionProducts
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatOddSources EarlierPairArithmetic.FermatBand7933

theorem root_cover {n y m : ℕ} (h : Branch n y m) (ne : y≠65537) (sf : Squarefree (seed n)) :
    seed n ∣ 65537*y*(∏p∈roots n y,p) := by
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
  have dvd := prod_dvd_prod_of_subset _ _ (fun p : ℕ=>p) cover
  rw [Nat.prod_primeFactors_of_squarefree sf,prod_insert zn,prod_insert yn,←Nat.mul_assoc] at dvd
  exact dvd

theorem windows {n y m : ℕ} (h : Branch n y m) (ne : y≠65537)
    (ey : Even (n.factorization y)) (ez : Even (n.factorization 65537))
    (sf : Squarefree (seed n)) (size : (ordinary n {65537,y}).card=18) (floor : 3088 ≤ n.factorization 2) :
    2^3047 < (∏p∈roots n y,p) ∧ 2^3042 < (∏p∈remainder n y,p) := by
  have ck : core.card=10 := by decide +kernel
  have card := card_sdiff_add_card_eq_card (base h)
  change (outside n y).card+core.card=(ordinary n {65537,y}).card at card
  have bsub : roots n y⊆outside n y := filter_subset _ _
  have bsmall := card_le_card bsub
  have massEq := mass h ne ey ez
  let e:=∑p∈remainder n y,(p+1).factorization 2
  change n.factorization 2=37+(roots n y).card+e at massEq
  have dy : 2^e ≤ ∏p∈remainder n y,(p+1) := by
    dsimp only [e]
    rw [←prod_pow_eq_pow_sum]
    exact prod_le_prod (fun _ _=>Nat.zero_le _) (fun p _=>Nat.le_of_dvd (Nat.succ_pos p) (Nat.ordProj_dvd (p+1) 2))
  have cap := dy.trans_lt (strict_product h ne)
  have small : 2^3043 ≤ 2^e := Nat.pow_le_pow_right (by decide) (by omega)
  have R : 2^3042 < ∏p∈remainder n y,p := by
    have both := small.trans_lt cap
    rw [show (2:ℕ)^3043=2^3042*2 from pow_succ 2 3042] at both
    omega
  refine ⟨?_,R⟩
  have yl := h.lower
  have pb := prod_pos (fun p (mp : p∈roots n y)=>(prime (mem_sdiff.mp (mem_filter.mp mp).1).1).1.pos)
  have bc := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by decide : 0<65537) (by omega : 0 < y)) pb)
    (root_cover h ne sf)
  have yh := h.upper
  have yp : 65537*y ≤ 2^41 := by omega
  by_contra! fail
  have bd := Nat.mul_le_mul yp fail
  rw [←pow_add,show 41+3047=3088 by decide] at bd
  have bound := Nat.pow_le_pow_right (by decide : 0<2) floor
  exact (Nat.not_succ_le_self _) (bc.trans (bd.trans bound))

end FermatBinaryPartitionProducts

/- Starting with a denominator at most 2^94 and eight remaining
unitary components, select five small components. Keeping the exact
successive cardinalities 8, 7, 6, 5, 4 saves over five binary digits
from the product bound. -/
namespace UnitaryFiveOfEight
open Finset FermatAdaptiveSeparation

private def budget : ℕ→ℕ
  | 0 => 1
  | k+1 => 2*(8-k)*(2^94*budget k)*budget k

private def price (k : ℕ) := 2*(8-k)*(2^94*budget k)
private theorem limits : ∀k : Fin 5, price k.val < 2^1565 := by decide +kernel

private theorem next_set {ι : Type*} [DecidableEq ι] (U T : Finset ι) (v : ι) :
    U\insert v T=(U\T).erase v := by
  ext p
  simp only [mem_sdiff,mem_insert,mem_erase]
  tauto

set_option exponentiation.threshold 2048 in
private theorem choose {ι : Type*} [DecidableEq ι] {U : Finset ι} {w : ι→ℕ} {N d : ℕ}
    (dp : 0 < d) (dc : d ≤ 2^94) (size : U.card=8) (pos : ∀p∈U,0 < w p)
    (eq : ratio N d*(∏p∈U,unit (w p))=2) (k : ℕ) (le : k ≤ 5) :
    ∃T⊆U,T.card=k ∧ (∀p∈T,w p<2^1565) ∧ (∏p∈T,w p) ≤ budget k ∧
      ∃N',ratio N' (d*(∏p∈T,w p))*(∏p∈U\T,unit (w p))=2 := by
  induction k with
  | zero =>
    exact ⟨∅,empty_subset _,by simp,by simp,by simp [budget],N,by simpa using eq⟩
  | succ k ih =>
    obtain ⟨T,sub,sz,individual,pb,N',rest⟩ := ih (by omega)
    let X:=U\T
    have diff := card_sdiff_add_card_eq_card sub
    change X.card+T.card=U.card at diff
    have len : X.card=8-k := by omega
    have positive := prod_pos (fun p mp=>pos p (sub mp))
    have point := UnitaryResidualComponents.first (Nat.mul_pos dp positive) len.le
      (card_pos.mp (show 0 < X.card by omega)) (fun p hp=>pos p (mem_sdiff.mp hp).1) rest
    obtain ⟨v,mv,bound⟩ := point
    have uv := (mem_sdiff.mp mv).1
    have vt := (mem_sdiff.mp mv).2
    have cost : w v ≤ price k := bound.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul dc pb))
    have indiv := cost.trans_lt (limits ⟨k,by omega⟩)
    refine ⟨insert v T,insert_subset uv sub,by rw [card_insert_of_notMem vt,sz],?_,?_,N'*(w v+1),?_⟩
    · intro p mp
      rcases mem_insert.mp mp with h|h
      · exact h ▸ indiv
      · exact individual p h
    · rw [prod_insert vt]
      exact Nat.mul_le_mul cost pb
    · have rem : U\insert v T=X.erase v := next_set U T v
      rw [rem,prod_insert vt,show d*(w v*(∏p∈T,w p))=(d*(∏p∈T,w p))*w v by ac_rfl,
        ←join (Nat.mul_pos dp positive) (pos v uv),mul_assoc,mul_prod_erase X (fun p=>unit (w p)) mv]
      exact rest

theorem five {ι : Type*} [DecidableEq ι] {U : Finset ι} {w : ι→ℕ} {N d : ℕ}
    (dp : 0 < d) (dc : d ≤ 2^94) (size : U.card=8) (pos : ∀p∈U,0 < w p)
    (eq : ratio N d*(∏p∈U,unit (w p))=2) :
    ∃T⊆U,T.card=5 ∧ (∀p∈T,w p<2^1565) ∧ (∏p∈T,w p)<2^3033 := by
  obtain ⟨T,sub,sz,each,bound,_⟩ := choose dp dc size pos eq 5 le_rfl
  exact ⟨T,sub,sz,each,bound.trans_lt (by decide +kernel : budget 5<2^3033)⟩

end UnitaryFiveOfEight

/- A finite product lemma for the eighteen-ordinary case. There are
eight ordinary points in two disjoint classes, three already counted.
Five small selections cannot cover both large class products, even when
one of the selections is the distinguished repeated component. -/
namespace FermatTwoLargeProducts
open Finset

theorem impossible {B R Q T : Finset ℕ} {y : ℕ} {w : ℕ→ℕ}
    (dis : Disjoint B R) (qs : Q⊆B∪R) (ts : T⊆insert y ((B∪R)\Q))
    (xc : (B∪R).card=8) (qc : Q.card=3) (tc : T.card=5) (pos : ∀p∈B∪R,0 < p)
    (ordinary : ∀p∈B∪R,w p=p) (yp : 2^61 ≤ w y)
    (bl : 2^3047 < ∏p∈B,p) (rl : 2^3042 < ∏p∈R,p)
    (qcap : (∏p∈Q,p) ≤ 2^67) (tcap : (∏p∈T,w p)<2^3033) : False := by
  let X:=B∪R
  let E:=T.erase y
  let K:=Q∪E
  have ep (p : ℕ) (hp : p∈E) : p∈X\Q :=
    (mem_insert.mp (ts (mem_of_mem_erase hp))).resolve_left (ne_of_mem_erase hp)
  have ds : Disjoint Q E := disjoint_left.mpr (fun p mq me=>(mem_sdiff.mp (ep p me)).2 mq)
  have sub : K⊆X := union_subset qs (fun _ hp=>(mem_sdiff.mp (ep _ hp)).1)
  have kc : K.card=Q.card+E.card := card_union_of_disjoint ds
  have kp : (∏p∈K,p)=(∏p∈Q,p)*(∏p∈E,p) := prod_union ds
  have eq : (∏p∈E,w p)=∏p∈E,p := prod_congr rfl (fun p hp=>ordinary p (mem_sdiff.mp (ep p hp)).1)
  have big : (∏p∈Q,p)*(∏p∈T,w p)<2^3100 := by
    calc _ ≤ 2^67*(∏p∈T,w p) := Nat.mul_le_mul_right _ qcap
         _ < 2^67*2^3033 := Nat.mul_lt_mul_of_pos_left tcap (by positivity)
         _ = _ := (pow_add (2:ℕ) 67 3033).symm
  by_cases hy : y∈T
  · have ec : E.card=4 := by dsimp [E]; rw [card_erase_of_mem hy,tc]
    have diff := card_sdiff_add_card_eq_card sub
    change X.card=8 at xc
    obtain ⟨v,sv⟩ := card_eq_one.mp (show (X\K).card=1 by omega)
    have outside (p : ℕ) (px : p∈X) (no : p∉K) : p=v := by
      have pv := mem_sdiff.mpr ⟨px,no⟩
      rw [sv] at pv
      exact mem_singleton.mp pv
    have one : B⊆K ∨ R⊆K := by
      by_cases bv : v∈B
      · right
        intro p pr
        by_contra bad
        exact disjoint_left.mp dis bv ((outside p (mem_union_right B pr) bad) ▸ pr)
      · left
        intro p pb
        by_contra bad
        exact bv ((outside p (mem_union_left R pb) bad) ▸ pb)
    have Kpos := prod_pos (fun p hp=>pos p (sub hp))
    have floor : 2^3042 < ∏p∈K,p := by
      rcases one with inc|inc
      · exact ((Nat.pow_le_pow_right (by decide : 0<2) (by decide : 3042 ≤ 3047)).trans_lt bl).trans_le
          (Nat.le_of_dvd Kpos (prod_dvd_prod_of_subset _ _ (fun p : ℕ=>p) inc))
      · exact rl.trans_le (Nat.le_of_dvd Kpos (prod_dvd_prod_of_subset _ _ (fun p : ℕ=>p) inc))
    have full := mul_prod_erase T w hy
    change w y*(∏p∈E,w p)=(∏p∈T,w p) at full
    rw [eq] at full
    have top : w y*(∏p∈K,p)<2^3100 := by
      rw [kp,show w y*((∏p∈Q,p)*(∏p∈E,p))=(∏p∈Q,p)*(w y*(∏p∈E,p)) by ac_rfl,full]
      exact big
    have lower := Nat.mul_le_mul yp floor.le
    exact (not_lt_of_ge (by decide +kernel : (2:ℕ)^3100 ≤ 2^61*2^3042)) (lower.trans_lt top)
  · have same : E=T := erase_eq_of_notMem hy
    have dominant : K=X := eq_of_subset_of_card_le sub (by rw [kc,qc,same,tc]; exact xc.le)
    have all : (∏p∈B,p)*(∏p∈R,p)=(∏p∈Q,p)*(∏p∈T,w p) := by
      calc _ = ∏p∈X,p := (prod_union dis).symm
           _ = ∏p∈K,p := dominant ▸ rfl
           _ = (∏p∈Q,p)*(∏p∈E,w p) := by rw [kp,eq]
           _ = _ := same ▸ rfl
    have lower := Nat.mul_le_mul bl.le rl.le
    rw [all] at lower
    exact (not_lt_of_ge (by decide +kernel : (2:ℕ)^3100 ≤ 2^3047*2^3042)) (lower.trans_lt big)

end FermatTwoLargeProducts

/- A denominator bound on the first three exterior primes rules out
exactly eighteen ordinary primes in the low binary-index branch. The
two large classes are the binary roots and their ordinary complement. -/
namespace FermatLowTwentyActual
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatResidualActual FermatFourteenthActual
open FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition

private def Q (q r t : ℕ) : Finset ℕ := {q,r,t}

private theorem core_and_three (q r t : ℕ) : C q r t=core∪Q q r t := by
  ext p
  simp only [C,Q,mem_union,mem_insert,mem_singleton]
  tauto

private theorem partition (n y : ℕ) : roots n y∪remainder n y=outside n y := by
  ext p
  simp only [roots,remainder,mem_filter,mem_union]
  tauto

private theorem distinct_classes (n y : ℕ) : Disjoint (roots n y) (remainder n y) :=
  disjoint_left.mpr (fun _ a b=>(mem_filter.mp b).2 (mem_filter.mp a).2)

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 3200 in
theorem close {n y m q r t : ℕ} (h : Branch n y m) (ne : y≠65537)
    (ey : Even (n.factorization y)) (ez : Even (n.factorization 65537))
    (yfour : 4 ≤ n.factorization y) (z128 : 128 ≤ n.factorization 65537) (ab : 3088 ≤ n.factorization 2)
    (sf : n.factorization 2 ≤ 12544 → Squarefree (seed n))
    (qm : q∈ordinary n {65537,y}\core) (rm : r∈ordinary n {65537,y}\insert q core)
    (tm : t∈ordinary n {65537,y}\insert r (insert q core)) (size : (ordinary n {65537,y}).card=18)
    (qt : q*r*t ≤ 2^67) (denom : FermatNormalizedPrefix.D q r*t ≤ 2^94) : False := by
  let P:=ordinary n {65537,y}
  let X:=outside n y
  let V:=X\Q q r t
  let U:=rest n q r t
  let w:=weight n
  have known := base h
  have two := Nat.dvd_of_mem_primeFactors (binary h)
  obtain ⟨bm,uc,positive,eq⟩ := prepare h.perfect two h.repeats known qm rm tm
  have qp := (prime (mem_sdiff.mp qm).1).1.pos
  have rp := (prime (mem_sdiff.mp rm).1).1.pos
  have tp := (prime (mem_sdiff.mp tm).1).1.pos
  rw [FermatNormalizedPrefix.successor qp rp tp] at eq
  have dp := Nat.mul_pos (FermatNormalizedPrefix.normalize qp rp).1 tp
  have ck : core.card=10 := by decide +kernel
  have xc : X.card=8 := by
    rw [show X=(ordinary n {65537,y})\core from rfl,card_sdiff_of_subset known,size,ck]
  have rq : r≠q := fun e=>(mem_sdiff.mp rm).2 (mem_insert.mpr (Or.inl e))
  have tr : t≠r := fun e=>(mem_sdiff.mp tm).2 (mem_insert.mpr (Or.inl e))
  have tq : t≠q := fun e=>(mem_sdiff.mp tm).2 (mem_insert_of_mem (mem_insert.mpr (Or.inl e)))
  have qrmem : q∉({r,t}:Finset ℕ) := by simp [rq.symm,tq.symm]
  have qc : (Q q r t).card=3 := by simp [Q,qrmem,tr.symm]
  have qprod : (∏p∈Q q r t,p)=q*r*t := by rw [Q,prod_insert qrmem,prod_pair tr.symm,mul_assoc]
  have qs : Q q r t⊆X := by
    intro p mp
    simp only [Q,mem_insert,mem_singleton] at mp
    rcases mp with e|e|e
    · exact e ▸ qm
    · exact e ▸ mem_sdiff.mpr ⟨(mem_sdiff.mp rm).1,fun c=>(mem_sdiff.mp rm).2 (mem_insert_of_mem c)⟩
    · exact e ▸ mem_sdiff.mpr ⟨(mem_sdiff.mp tm).1,fun c=>(mem_sdiff.mp tm).2 (mem_insert_of_mem (mem_insert_of_mem c))⟩
  have vc : V.card=5 := by
    rw [show V=X\Q q r t from rfl,card_sdiff_of_subset qs,xc,qc]
  have csub : C q r t⊆P := insert_subset (mem_sdiff.mp tm).1
    (insert_subset (mem_sdiff.mp rm).1 (insert_subset (mem_sdiff.mp qm).1 known))
  have ordinary_p (p : ℕ) (mp : p∈X) := (mem_sdiff.mp mp).1
  have gone (p : ℕ) (mp : p∈V) := (mem_filter.mp (ordinary_p p (mem_sdiff.mp mp).1)).2
  have rep (p : ℕ) (m : p∈({65537,y}:Finset ℕ)) : p∈U := by
    obtain ⟨pp,nt,dv⟩ := (h.repeats p).mp m
    exact mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self _ (by decide : 2≠0)).trans dv,h.perfect.2.ne'⟩,
      fun c=>(mem_filter.mp (csub c)).2 m⟩
  have yi : y∉V := fun m=>gone y m (by simp)
  have zi : 65537∉insert y V := fun m=>(mem_insert.mp m).elim (fun e=>ne e.symm) (fun v=>gone _ v (by simp))
  have yd : y≠2 := ((h.repeats y).mp (by simp)).2.1
  have bi : 2∉insert 65537 (insert y V) := by
    intro m
    simp only [mem_insert] at m
    rcases m with e|e|v
    · omega
    · exact yd e.symm
    · exact (prime (ordinary_p _ (mem_sdiff.mp v).1)).2 rfl
  have support : U=insert 2 (insert 65537 (insert y V)) := by
    ext p
    constructor
    · intro mp
      by_cases b : p=2
      · simp [b]
      by_cases z : p=65537
      · simp [z]
      by_cases e : p=y
      · simp [e]
      have outsideC := (mem_sdiff.mp mp).2
      rw [core_and_three] at outsideC
      have po : p∈P := mem_filter.mpr ⟨mem_erase.mpr ⟨b,(mem_sdiff.mp mp).1⟩,by simp [z,e]⟩
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨po,fun c=>outsideC (mem_union_left _ c)⟩,fun q'=>outsideC (mem_union_right _ q')⟩)))
    · intro mp
      simp only [mem_insert] at mp
      rcases mp with e|e|e|mp
      · exact e ▸ bm
      · exact e ▸ rep _ (by simp)
      · exact e ▸ rep _ (by simp)
      have ox := (mem_sdiff.mp mp).1
      have po := ordinary_p p ox
      exact mem_sdiff.mpr ⟨mem_of_mem_erase (mem_filter.mp po).1,fun c=>by
        rw [core_and_three] at c
        exact (mem_union.mp c).elim (mem_sdiff.mp ox).2 (mem_sdiff.mp mp).2⟩
  have sz : U.card=8 := by rw [support,card_insert_of_notMem bi,card_insert_of_notMem zi,card_insert_of_notMem yi,vc]
  have global := UnitaryResidualComponents.component_bound dp denom sz.le positive eq 2 bm
  have cap : n.factorization 2 ≤ 12544 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    exact global.trans (by decide +kernel : (2*8*(2:ℕ)^94)^(2^(8-1)) ≤ 2^12544)
  obtain ⟨largeB,largeR⟩ := FermatBinaryPartitionProducts.windows h ne ey ez (sf cap) size ab
  obtain ⟨T,subT,cT,each,pT⟩ := UnitaryFiveOfEight.five dp denom sz positive eq
  have binaryLarge : 2^1565 ≤ w 2 := Nat.pow_le_pow_right (by decide) (by omega)
  have zLarge : 2^1565 ≤ w 65537 := (by decide +kernel : (2:ℕ)^1565 ≤ 65537^128).trans
    (Nat.pow_le_pow_right (by decide) z128)
  have subsetT : T⊆insert y V := by
    intro p mp
    have uv := subT mp
    change p∈U at uv
    rw [support] at uv
    rcases mem_insert.mp uv with e|e
    · subst p; exact False.elim ((not_lt_of_ge binaryLarge) (each _ mp))
    rcases mem_insert.mp e with z|v
    · subst p; exact False.elim ((not_lt_of_ge zLarge) (each _ mp))
    · exact v
  have ordinaryW (p : ℕ) (mp : p∈X) : w p=p := by
    have po := ordinary_p p mp
    obtain ⟨pr,nt⟩ := prime po
    have out := (mem_filter.mp po).2
    have one := simple h (mem_of_mem_erase (mem_filter.mp po).1) nt
      (fun e=>out (by simp [e])) (fun e=>out (by simp [e]))
    simp only [w,weight,one,pow_one]
  have powerY : 2^61 ≤ w y := (by decide +kernel : 2^61 ≤ 40423^4).trans
    ((Nat.pow_le_pow_left h.lower 4).trans (Nat.pow_le_pow_right (by have := h.lower; omega) yfour))
  apply FermatTwoLargeProducts.impossible (B:=roots n y) (R:=remainder n y) (Q:=Q q r t) (T:=T)
    (w:=w) (y:=y) (distinct_classes n y)
  · rw [partition]; exact qs
  · rw [partition]; exact subsetT
  · rw [partition]; exact xc
  · exact qc
  · exact cT
  · rw [partition]; exact fun p mp=>(prime (ordinary_p p mp)).1.pos
  · rw [partition]; exact ordinaryW
  · exact powerY
  · exact largeB
  · exact largeR
  · simpa only [qprod] using qt
  · exact pT

end FermatLowTwentyActual

/- Rule out eighteen ordinary odd primes in the low branch using the
finite binary-squarefreeness bound only up to exponent 12544. -/
namespace FermatLowTwentyComplete
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatK4MultiplierWindow

theorem counted {n y m:ℕ} (h:Branch n y m) (ne:y≠65537) (y4:4∣n.factorization y)
    (a48:48≤n.factorization 2)
    (sf:n.factorization 2≤12544 → Squarefree (2^n.factorization 2+1)) :
    20≤(ordinary n {65537,y}).card := by
  have eq:({65537,y}:Finset ℕ)={y,65537}:=Finset.pair_comm _ _
  have hn:=h.perfect
  have two:=Nat.dvd_of_mem_primeFactors (FermatK4CutoffPrimes.binary h)
  have spec:∀p:ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n:=by simpa only [←eq] using h.repeats
  have known:=FermatBinaryPartition.base h
  rw [eq] at known ⊢
  have yl:=h.lower
  have yh:=h.upper
  have cap:y≤FermatBaseInterval.maximumY:=by unfold FermatBaseInterval.maximumY; omega
  have a:=FermatK4First193.lower_exponent h a48
  have dv:=FermatLowDirectPhase.divisible hn spec yl yh known
  have pos (v:ℕ) (vm:v∈({y,65537}:Finset ℕ)) : 0<n.factorization v:=by
    obtain ⟨pr,_,sq⟩:=(spec v).mp vm
    exact pr.factorization_pos_of_dvd hn.2.ne' ((dvd_pow_self _ (by decide : 2≠0)).trans sq)
  have z128:=Nat.le_of_dvd (pos 65537 (by simp)) dv
  have yfour:=Nat.le_of_dvd (pos y (by simp)) y4
  have evy:=even_iff_two_dvd.mpr ((by decide : 2∣4).trans y4)
  have evz:=even_iff_two_dvd.mpr ((by decide : 2∣128).trans dv)
  have at18:=FermatLowDirectPhase.count hn two spec ne yl yh y4 (by omega) known
  have ⟨k,hk⟩:=FermatOutsideParity.even_card hn two spec ne (by omega) (by decide) known
  have cd:=card_sdiff_add_card_eq_card known
  have core10:core.card=10:=by decide +kernel
  by_contra! bad
  have size:(ordinary n {y,65537}).card=18:=by omega
  obtain ⟨q,qm,r,rm,t,tm,qr,rt,qc,rc,tc,qmin,rmin,tmin⟩:=
    FermatThirteenthComplete.first_three hn two spec ne (by omega) cap (Or.inl ⟨rfl,yl⟩) a48 known
  change q<177482 at qc
  change r≤2500000 at rc
  have w:=FermatLowTripleProduct18.product hn two spec ne yl cap yfour (by omega) a48 known size qm rm qr
    (by omega) rc qmin rmin (show 0<t by omega) tmin
  have d:=FermatDenominatorActual.bound hn two spec ne yl yh yfour (by omega) a48 known size qm rm tm rt tc qmin rmin tmin
  rw [←eq] at qm rm tm size
  exact FermatLowTwentyActual.close h ne evy evz yfour z128 a sf qm rm tm size w d

end FermatLowTwentyComplete

namespace FermatLowTwentyComplete
open Finset FermatK4MultiplierWindow FermatActualExterior

theorem twenty {n y m:ℕ} (h:Branch n y m) (ne:y≠65537) (y4:4∣n.factorization y)
    (a48:48≤n.factorization 2) : 20≤(ordinary n {65537,y}).card :=
  counted h ne y4 a48 (fun small=>FermatBinaryLiftFinal.squarefree h (by omega))

end FermatLowTwentyComplete
