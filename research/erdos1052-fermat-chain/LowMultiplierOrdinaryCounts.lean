import LowBinaryRankBounds
import ExtendedBinarySquarefreeBound

/-! In the low 7933/19423 branch, at most twenty-four ordinary primes
force the binary exponent below 466958. In particular, a composite
odd multiplier requires at least twenty-six ordinary primes. -/
namespace FermatCompositeTwentySix
open Finset EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933 FermatK4MultiplierWindow
open FermatK4CutoffPrimes FermatBinaryPartition FermatResidualActual FermatFourteenthActual

theorem window {n y m : ℕ} (h : Branch n y m) (ne : y≠65537)
    (ey : Even (n.factorization y)) (ez : Even (n.factorization 65537)) (a48 : 48 ≤ n.factorization 2)
    (sf : n.factorization 2 ≤ 974848 → Squarefree (seed n)) (few : (ordinary n {65537,y}).card ≤ 24) :
    n.factorization 2 ≤ 466957 := by
  have order : ({65537,y}:Finset ℕ)={y,65537} := pair_comm _ _
  have spec : ∀p : ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by simpa only [←order] using h.repeats
  have known := base h
  have known' := order ▸ known
  have yl := h.lower
  have yh := h.upper
  have capY : y ≤ FermatBaseInterval.maximumY := by unfold FermatBaseInterval.maximumY; omega
  have two := Nat.dvd_of_mem_primeFactors (binary h)
  obtain ⟨q,qm,r,rm,t,tm,qr,rt,qc,rc,tc,_⟩ :=
    FermatThirteenthComplete.first_three h.perfect two spec ne (by omega) capY (Or.inl ⟨rfl,yl⟩) a48 known'
  change q<177482 at qc
  change r ≤ 2500000 at rc
  rw [←order] at qm rm tm
  let P:=ordinary n {65537,y}
  let j:=P.card
  change j ≤ 24 at few
  have sub : C q r t⊆P := insert_subset (mem_sdiff.mp tm).1 (insert_subset (mem_sdiff.mp rm).1
    (insert_subset (mem_sdiff.mp qm).1 known))
  have cs : core.card=10 := by decide +kernel
  have count : (C q r t).card=13 := by simp [C,(mem_sdiff.mp tm).2,(mem_sdiff.mp rm).2,(mem_sdiff.mp qm).2,cs]
  have rank : 13 ≤ j := count ▸ card_le_card sub
  obtain ⟨bin,sz,pos,perfect⟩ := prepare h.perfect two h.repeats known qm rm tm
  change (rest n q r t).card+10 ≤ j at sz
  have qp := (prime (mem_sdiff.mp qm).1).1.pos
  have rp := (prime (mem_sdiff.mp rm).1).1.pos
  have tp := (prime (mem_sdiff.mp tm).1).1.pos
  have dp : 0 < den q r t := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0<34360432957) qp) rp) tp
  have dc : den q r t ≤ 2^109 := by
    calc _ ≤ 34360432957*177481*2500000*26100000000 := by unfold den; gcongr <;> omega
         _ ≤ _ := by decide +kernel
  have qs : q*r*t ≤ 2^75 := by
    calc _ ≤ 177481*2500000*26100000000 := by gcongr <;> omega
         _ ≤ _ := by decide +kernel
  have sfNow := sf ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (UnitaryResidualComponents.high dp (dc.trans (by decide : (2:ℕ)^109 ≤ 2^114))
      (show (rest n q r t).card ≤ 14 by omega) pos perfect 2 bin))
  have bound := FermatBinaryRank.parameter h ne ey ez sfNow qm rm tm rank
  change 2^n.factorization 2 ≤ 2^(j+28)*(q*r*t)*(2*(j-10)*den q r t)^(2^(j-12)-1) at bound
  have factor : 2*(j-10)*den q r t ≤ 2^114 :=
    (Nat.mul_le_mul (show 2*(j-10) ≤ 28 by omega) dc).trans (by decide +kernel)
  have exp : 2^(j-12)-1 ≤ 4095 := Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide : 0<2) (show j-12 ≤ 12 by omega)) 1
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  calc 2^n.factorization 2 ≤ _ := bound
       _ ≤ 2^52*2^75*((2:ℕ)^114)^4095 := Nat.mul_le_mul
         (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (by omega)) qs)
         ((Nat.pow_le_pow_left factor _).trans (Nat.pow_le_pow_right (pow_pos (by decide : 0<2) 114) exp))
       _ = 2^466957 := by rw [←pow_mul,←pow_add,←pow_add]

theorem composite {n y m : ℕ} (h : Branch n y m) (ne : y≠65537) (y4 : 4∣n.factorization y)
    (a48 : 48 ≤ n.factorization 2) (sf : n.factorization 2 ≤ 974848 → Squarefree (seed n))
    (np : ¬m.Prime) : 26 ≤ (ordinary n {65537,y}).card := by
  have e := h.exponent
  have p := Nat.minFac_prime (by omega : m≠1)
  have min := FermatK4First193.least_prime h p (Nat.minFac_dvd m)
  have floor := (Nat.pow_le_pow_left min 2).trans (Nat.minFac_sq_le_self h.odd.pos np)
  have order : ({65537,y}:Finset ℕ)={y,65537} := pair_comm _ _
  have spec : ∀p : ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by simpa only [←order] using h.repeats
  have known := base h
  have zd := FermatLowDirectPhase.divisible h.perfect spec h.lower h.upper (order ▸ known)
  have ey := even_iff_two_dvd.mpr ((by decide : 2∣4).trans y4)
  have ez := even_iff_two_dvd.mpr ((by decide : 2∣128).trans zd)
  have yl := h.lower
  obtain ⟨k,hk⟩ := FermatOutsideParity.even_card h.perfect (Nat.dvd_of_mem_primeFactors (binary h))
    h.repeats ne.symm (by decide) (by omega) known
  have card := card_sdiff_add_card_eq_card known
  have core10 : core.card=10 := by decide +kernel
  by_contra! low
  have small : (ordinary n {65537,y}).card ≤ 24 := by omega
  have stop := window h ne ey ez a48 sf small
  omega

end FermatCompositeTwentySix

/- With at most thirty-two ordinary primes, the product of the first three primes
outside the core is bounded much more sharply than their individual caps. -/
namespace FermatLowTripleProduct32
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatAdaptiveSeparation FermatBaseInterval

def W:ℕ := 2^34*20000000000
def pairCap:ℚ := 1+1/63463+63464/(2:ℚ)^34

private theorem pair_limit {q r:ℕ} (floor:63463 ≤ q) (qr:q ≤ r) (prod:(2:ℕ)^34 ≤ q*r) :
    base q r ≤ (68719476736/34360432957:ℚ)*pairCap := by
  have ql:(63463:ℚ) ≤ q:=by exact_mod_cast floor
  have rl:(63463:ℚ) ≤ r:=by exact_mod_cast floor.trans qr
  have b:(2:ℚ)^34 ≤ (q:ℚ)*r:=by exact_mod_cast prod
  have cr:=mul_nonneg (sub_nonneg.mpr ql) (sub_nonneg.mpr rl)
  have sum:(q:ℚ)+r ≤ (q:ℚ)*r/63463+63463:=by linarith only [cr]
  have cap:63464/((q:ℚ)*r) ≤ 63464/(2:ℚ)^34:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) b
  have q0:(0:ℚ)<q:=by linarith
  have r0:(0:ℚ)<r:=by linarith
  have frac: (1+1/(q:ℚ))*(1+1/(r:ℚ)) ≤ 1+1/63463+63464/((q:ℚ)*r) := by
    field_simp [q0.ne',r0.ne']
    nlinarith only [sum]
  unfold base pairCap
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (frac.trans (by linarith only [cap])) (by norm_num)

private theorem unit_le {x b:ℕ} (pos:0<b) (le:b ≤ x) : unit x ≤ unit b := by
  unfold unit
  exact add_le_add_right (one_div_le_one_div_of_le (by exact_mod_cast pos) (by exact_mod_cast le)) 1

theorem product {n y q r t:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne:y≠65537)
    (yl:40423 ≤ y) (yh:y ≤ maximumY) (ey:4 ≤ n.factorization y) (ez:16 ≤ n.factorization 65537)
    (a48:48 ≤ n.factorization 2) (known:core⊆ordinary n {y,65537}) (size:(ordinary n {y,65537}).card≤32)
    (qm:q∈ordinary n {y,65537}\core) (rm:r∈ordinary n {y,65537}\insert q core)
    (qr:q<r) (qb:q ≤ 177481) (rb:r ≤ 2500000)
    (qmin:∀v∈ordinary n {y,65537}\core,q ≤ v) (rmin:∀v∈ordinary n {y,65537}\insert q core,r ≤ v)
    (tp:0<t) (tmin:∀v∈ordinary n {y,65537}\insert r (insert q core),t ≤ v) :
    q*r*t ≤ W := by
  obtain ⟨floor,margin⟩:=FermatLowPrefixData.details hn two spec ne yl yh a48 known qm rm qmin rmin
  let X:=ordinary n {y,65537}\insert r (insert q core)
  let f:=fun p:ℕ=>1/(p:ℚ)
  have sub:insert r (insert q core)⊆ordinary n {y,65537}:=insert_subset (mem_sdiff.mp rm).1
    (insert_subset (mem_sdiff.mp qm).1 known)
  have cs:core.card=10:=by decide +kernel
  have countX:X.card≤20:=by
    rw [show X=(ordinary n {y,65537}\insert r (insert q core)) from rfl,card_sdiff_of_subset sub]
    simp only [card_insert_of_notMem (mem_sdiff.mp rm).2,card_insert_of_notMem (mem_sdiff.mp qm).2,cs]
    omega
  have harmonic : ∑p∈X,f p ≤ 20/(t:ℚ) := by
    calc _ ≤ ∑_p∈X,(1/(t:ℚ)):=sum_le_sum (fun p hp=>one_div_le_one_div_of_le
              (by exact_mod_cast tp) (by exact_mod_cast tmin p hp))
         _ = (X.card:ℚ)/t := by simp; ring
         _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast countX) (Nat.cast_nonneg t)
  have lower:=FermatThirteenthActual.abundance hn two spec ne (by omega) (by decide) a48 known qm rm margin
  change 1/1000000000 < ∑p∈X,f p at lower
  have lt:=lower.trans_le harmonic
  have tq:(0:ℚ)<t:=by exact_mod_cast tp
  have upperT:t ≤ 20000000000 := by
    have := (lt_div_iff₀ tq).mp lt
    have b:(t:ℚ)<20000000000:=by linarith only [this]
    exact_mod_cast b.le
  by_cases tiny:t ≤ 50000000
  · exact (Nat.mul_le_mul (Nat.mul_le_mul qb rb) tiny).trans (by decide +kernel)
  by_cases small:q*r ≤ 2^34
  · exact Nat.mul_le_mul small upperT
  have prod:=pair_limit floor qr.le (le_of_lt (Nat.lt_of_not_ge small))
  have byy:=unit_le (by positivity : 0<(40423:ℕ)^4) ((Nat.pow_le_pow_left yl 4).trans
    (Nat.pow_le_pow_right (by omega : 0<y) ey))
  have bzz:=unit_le (by positivity : 0<(65537:ℕ)^16) (Nat.pow_le_pow_right (by norm_num : 0<65537) ez)
  have bbb:=unit_le (by positivity : 0<(2:ℕ)^48) (Nat.pow_le_pow_right (by decide : 0<2) a48)
  have ah:=FermatLowPrefixData.estimate hn two spec ne known qm rm
  change 2*(1-∑p∈X,f p) ≤ _ at ah
  have hh:∑p∈X,f p ≤ 20/50000000:=harmonic.trans (div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (by exact_mod_cast (show 50000000 ≤ t by omega)))
  have num:(68719476736/34360432957:ℚ)*pairCap*unit (40423^4)*unit (65537^16)*unit (2^48) <
      2*(1-20/50000000) := by decide +kernel
  have maxA:base q r*unit (y^n.factorization y)*unit (65537^n.factorization 65537)*unit (2^n.factorization 2) ≤
      (68719476736/34360432957:ℚ)*pairCap*unit (40423^4)*unit (65537^16)*unit (2^48):=by
    have un (v:ℕ):0 ≤ unit v:=add_nonneg zero_le_one (one_div_nonneg.mpr (Nat.cast_nonneg v))
    have bn:0 ≤ base q r:=mul_nonneg (mul_nonneg (by norm_num) (un q)) (un r)
    have p0:0 ≤ (68719476736/34360432957:ℚ)*pairCap:=bn.trans prod
    exact mul_le_mul (mul_le_mul (mul_le_mul prod byy (un _) p0) bzz (un _) (mul_nonneg p0 (un _)))
      bbb (un _) (mul_nonneg (mul_nonneg p0 (un _)) (un _))
  linarith only [ah,maxA,num,hh]

end FermatLowTripleProduct32

/- In the low 7933/19423 branch, at most thirty-two ordinary primes
force a below 114294805. Three prime factors of the odd multiplier,
counted with multiplicity, require thirty-four ordinary primes. -/
namespace FermatTripleThirtyFour
open Finset EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933 FermatK4MultiplierWindow
open FermatK4CutoffPrimes FermatBinaryPartition FermatResidualActual FermatFourteenthActual

private theorem exponent_product {a b k : ℕ} (h : 2^a ≤ ((2:ℕ)^b)^k) : a ≤ b*k := by
  rw [← pow_mul] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h

private theorem exponent_sum {a b c d k : ℕ} (h : 2^a ≤ 2^b*2^c*((2:ℕ)^d)^k) :
    a ≤ b+c+d*k := by
  rw [←pow_mul, ←pow_add, ←pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h

theorem window {n y m : ℕ} (h : Branch n y m) (ne : y≠65537)
    (ey : Even (n.factorization y)) (ez : Even (n.factorization 65537))
    (yfour : 4 ≤ n.factorization y) (z16 : 16 ≤ n.factorization 65537) (a48 : 48 ≤ n.factorization 2)
    (sf : n.factorization 2 ≤ 228589568 → Squarefree (seed n)) (few : (ordinary n {65537,y}).card ≤ 32) :
    n.factorization 2 ≤ 114294804 := by
  have order : ({65537,y}:Finset ℕ)={y,65537} := pair_comm _ _
  have spec : ∀p : ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by simpa only [←order] using h.repeats
  have known := base h
  have known' := order ▸ known
  have yl := h.lower
  have yh := h.upper
  have capY : y ≤ FermatBaseInterval.maximumY := by unfold FermatBaseInterval.maximumY; omega
  have two := Nat.dvd_of_mem_primeFactors (binary h)
  obtain ⟨q,qm,r,rm,t,tm,qr,rt,qc,rc,tc,qmin,rmin,tmin⟩ :=
    FermatThirteenthComplete.first_three h.perfect two spec ne (by omega) capY (Or.inl ⟨rfl,yl⟩) a48 known'
  change q<177482 at qc
  change r ≤ 2500000 at rc
  have size' : (ordinary n {y,65537}).card ≤ 32 := order ▸ few
  have wbound := FermatLowTripleProduct32.product h.perfect two spec ne yl capY yfour z16 a48 known'
    size' qm rm qr (by omega) rc qmin rmin (show 0 < t by omega) tmin
  rw [←order] at qm rm tm
  let P:=ordinary n {65537,y}
  let j:=P.card
  change j ≤ 32 at few
  have sub : C q r t⊆P := insert_subset (mem_sdiff.mp tm).1 (insert_subset (mem_sdiff.mp rm).1
    (insert_subset (mem_sdiff.mp qm).1 known))
  have cs : core.card=10 := by decide +kernel
  have count : (C q r t).card=13 := by simp [C,(mem_sdiff.mp tm).2,(mem_sdiff.mp rm).2,(mem_sdiff.mp qm).2,cs]
  have rank : 13 ≤ j := count ▸ card_le_card sub
  obtain ⟨bin,sz,pos,perfect⟩ := prepare h.perfect two h.repeats known qm rm tm
  change (rest n q r t).card+10 ≤ j at sz
  have qp := (prime (mem_sdiff.mp qm).1).1.pos
  have rp := (prime (mem_sdiff.mp rm).1).1.pos
  have tp := (prime (mem_sdiff.mp tm).1).1.pos
  have dp : 0 < den q r t := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0<34360432957) qp) rp) tp
  have fact : 44*den q r t ≤ 2^109 := by
    calc _ = (44*34360432957)*(q*r*t) := by unfold den; ring
         _ ≤ (44*34360432957)*FermatLowTripleProduct32.W := Nat.mul_le_mul_left _ wbound
         _ ≤ _ := by decide +kernel
  have qs : q*r*t ≤ 2^69 := wbound.trans (by decide +kernel)
  have component := UnitaryResidualComponents.component_bound dp (le_refl _)
    (show (rest n q r t).card ≤ 22 by omega) pos perfect 2 bin
  have sizeA : 2^n.factorization 2 ≤ ((2:ℕ)^109)^(2^(22-1)) := component.trans (Nat.pow_le_pow_left fact _)
  have initial := exponent_product sizeA
  have sfNow := sf initial
  have bound := FermatBinaryRank.parameter h ne ey ez sfNow qm rm tm rank
  change 2^n.factorization 2 ≤ 2^(j+28)*(q*r*t)*(2*(j-10)*den q r t)^(2^(j-12)-1) at bound
  have factor : 2*(j-10)*den q r t ≤ 2^109 :=
    (Nat.mul_le_mul_right _ (show 2*(j-10) ≤ 44 by omega)).trans fact
  have exp : 2^(j-12)-1 ≤ 1048575 := Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide : 0<2) (show j-12 ≤ 20 by omega)) 1
  apply exponent_sum (b:=60) (c:=69) (d:=109) (k:=1048575)
  exact bound.trans (Nat.mul_le_mul
         (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) (by omega)) qs)
         ((Nat.pow_le_pow_left factor _).trans (Nat.pow_le_pow_right (pow_pos (by decide : 0<2) 109) exp)))

theorem triple {n y m p q r : ℕ} (h : Branch n y m) (ne : y≠65537) (y4 : 4∣n.factorization y)
    (a48 : 48 ≤ n.factorization 2) (sf : n.factorization 2 ≤ 228589568 → Squarefree (seed n))
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (dvd : p*q*r∣m) : 34 ≤ (ordinary n {65537,y}).card := by
  have e := h.exponent
  have pl := FermatK4First193.least_prime h pp (((dvd_mul_right p q).trans (dvd_mul_right _ r)).trans dvd)
  have ql := FermatK4First193.least_prime h qp (((dvd_mul_left q p).trans (dvd_mul_right _ r)).trans dvd)
  have rl := FermatK4First193.least_prime h rp ((dvd_mul_left r _).trans dvd)
  have mf := (Nat.mul_le_mul (Nat.mul_le_mul pl ql) rl).trans (Nat.le_of_dvd h.odd.pos dvd)
  have order : ({65537,y}:Finset ℕ)={y,65537} := pair_comm _ _
  have spec : ∀p : ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by simpa only [←order] using h.repeats
  have known := base h
  have zd := FermatLowDirectPhase.divisible h.perfect spec h.lower h.upper (order ▸ known)
  have ey := even_iff_two_dvd.mpr ((by decide : 2∣4).trans y4)
  have ez := even_iff_two_dvd.mpr ((by decide : 2∣128).trans zd)
  have yl := h.lower
  obtain ⟨k,hk⟩ := FermatOutsideParity.even_card h.perfect (Nat.dvd_of_mem_primeFactors (binary h))
    h.repeats ne.symm (by decide) (by omega) known
  have card := card_sdiff_add_card_eq_card known
  have core10 : core.card=10 := by decide +kernel
  by_contra! low
  have small : (ordinary n {65537,y}).card ≤ 32 := by omega
  have present (p : ℕ) (mem : p∈({65537,y}:Finset ℕ)) : 0 < n.factorization p := by
    obtain ⟨pr,_,ps⟩ := (h.repeats p).mp mem
    exact pr.factorization_pos_of_dvd h.perfect.2.ne' ((dvd_pow_self p (by decide : 2≠0)).trans ps)
  have yf := Nat.le_of_dvd (present y (by simp)) y4
  have zf := Nat.le_of_dvd (present 65537 (by simp)) zd
  have stop := window h ne ey ez yf (by omega) a48 sf small
  omega

end FermatTripleThirtyFour

/- An exponent bound for a low-index configuration, allowing the
binary component to have a repeated prime divisor. -/
namespace FermatRamifiedRank
open Finset EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933 FermatK4MultiplierWindow
open FermatK4CutoffPrimes FermatBinaryPartition FermatResidualActual FermatFourteenthActual

def WindowTest : Prop :=
  ∀p:ℕ,40423≤p → p<17000000 → 32∣p-1 → ¬(2^(p-1)≡1 [MOD p^2])

theorem parameter {n y m q r t:ℕ} (h:Branch n y m) (ne:y≠65537)
    (ey:Even (n.factorization y)) (ez:Even (n.factorization 65537)) (test:WindowTest)
    (qm : q∈ordinary n {65537,y}\core) (rm : r∈ordinary n {65537,y}\insert q core)
    (tm : t∈ordinary n {65537,y}\insert r (insert q core))
    (rank : 13 ≤ (ordinary n {65537,y}).card) :
    let a:=n.factorization 2
    let j:=(ordinary n {65537,y}).card
    2^a ≤ (a*2^(j+28))*(q*r*t)*(2*(j-10)*den q r t)^(2^(j-12)-1) := by
  let a:=n.factorization 2
  let j:=(ordinary n {65537,y}).card
  change 13 ≤ j at rank
  have exp:=h.exponent
  have ap:0<a:=by dsimp only [a]; have :=h.odd.pos; omega
  apply FermatBinaryRank.parameter_loss h ap _ qm rm tm rank
  change 2^a ≤ a*2^(j+28)*(∏p∈roots n y,p) ∧ 2^a ≤ a*2^(j+28)*(∏p∈remainder n y,p)
  constructor
  · have yz : 65537*y ≤ (2:ℕ)^41 :=
      (Nat.mul_le_mul_left 65537 h.upper.le).trans (by decide +kernel)
    have c := yz.trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 41≤j+28))
    calc 2^a ≤ seed n := Nat.le_succ _
         _ ≤ _ := FermatBinaryRootLoss.bound h ne test
         _ ≤ _ := Nat.mul_le_mul_right _ (by rw [Nat.mul_comm (65537*y)]; exact Nat.mul_le_mul_left a c)
  · have lower := FermatBinaryRankProducts.remainder_class h ne ey ez
    exact lower.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ ap))

private theorem component_log {a b e:ℕ} (h:2^a ≤ ((2:ℕ)^b)^e) : a≤b*e := by
  rw [←pow_mul] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h

private theorem parameter_log {a u v w b e:ℕ}
    (h:2^a ≤ 2^u*2^v*2^w*((2:ℕ)^b)^e) : a≤u+v+w+b*e := by
  rw [←pow_mul,←pow_add,←pow_add,←pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h

theorem window {n y m J b u:ℕ} (h : Branch n y m) (ne : y≠65537)
    (ey : Even (n.factorization y)) (ez : Even (n.factorization 65537)) (a48 : 48≤n.factorization 2)
    (test:WindowTest) (few:(ordinary n {65537,y}).card ≤ J)
    (basecap:2*(J-10)*(34360432957*177481*2500000*26100000000)≤2^b)
    (logcap:b*2^(J-10-1)≤2^u) :
    n.factorization 2 ≤ u+(J+28)+74+b*(2^(J-12)-1) := by
  have order : ({65537,y}:Finset ℕ)={y,65537} := pair_comm _ _
  have spec : ∀p : ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by simpa only [←order] using h.repeats
  have known := base h
  have known' := order ▸ known
  have yl := h.lower
  have yh := h.upper
  have capY : y ≤ FermatBaseInterval.maximumY := by unfold FermatBaseInterval.maximumY; omega
  have two := Nat.dvd_of_mem_primeFactors (binary h)
  obtain ⟨q,qm,r,rm,t,tm,qr,rt,qc,rc,tc,_⟩ :=
    FermatThirteenthComplete.first_three h.perfect two spec ne (by omega) capY (Or.inl ⟨rfl,yl⟩) a48 known'
  change q<177482 at qc
  change r ≤ 2500000 at rc
  rw [←order] at qm rm tm
  let P:=ordinary n {65537,y}
  let j:=P.card
  change j ≤ J at few
  have sub : C q r t⊆P := insert_subset (mem_sdiff.mp tm).1 (insert_subset (mem_sdiff.mp rm).1
    (insert_subset (mem_sdiff.mp qm).1 known))
  have cs : core.card=10 := by decide +kernel
  have count : (C q r t).card=13 := by simp [C,(mem_sdiff.mp tm).2,(mem_sdiff.mp rm).2,(mem_sdiff.mp qm).2,cs]
  have rank : 13 ≤ j := count ▸ card_le_card sub
  obtain ⟨bin,sz,pos,perfect⟩ := prepare h.perfect two h.repeats known qm rm tm
  change (rest n q r t).card+10 ≤ j at sz
  have qp := (prime (mem_sdiff.mp qm).1).1.pos
  have rp := (prime (mem_sdiff.mp rm).1).1.pos
  have tp := (prime (mem_sdiff.mp tm).1).1.pos
  have dp : 0 < den q r t := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0<34360432957) qp) rp) tp
  have dc : 2*(J-10)*den q r t ≤ 2^b := by
    apply le_trans _ basecap
    apply Nat.mul_le_mul_left
    unfold den
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega : q≤177481)) rc) tc
  have qs : q*r*t ≤ (2:ℕ)^74 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (by omega : q≤177481) rc) tc).trans (by decide +kernel)
  have component := UnitaryResidualComponents.component_bound dp (le_refl _)
    (show (rest n q r t).card≤J-10 by omega) pos perfect 2 bin
  have A : n.factorization 2 ≤ 2^u := (component_log (component.trans (Nat.pow_le_pow_left dc _))).trans logcap
  have rankBound := parameter h ne ey ez test qm rm tm rank
  have cost : 2*(j-10)*den q r t≤2^b :=
    (Nat.mul_le_mul_right _ (by omega : 2*(j-10)≤2*(J-10))).trans dc
  have E : 2^(j-12)-1≤2^(J-12)-1 := Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide) (by omega : j-12≤J-12)) 1
  apply parameter_log (u:=u) (v:=J+28) (w:=74) (b:=b) (e:=2^(J-12)-1)
  apply rankBound.trans
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul A (Nat.pow_le_pow_right (by decide) (by omega : j+28≤J+28))) qs)
    ((Nat.pow_le_pow_left cost _).trans (Nat.pow_le_pow_right (pow_pos (by decide : 0<2) b) E))

theorem ramified_count {n y m J b u threshold:ℕ} (h:Branch n y m) (ne:y≠65537)
    (y4:4∣n.factorization y) (a48:48≤n.factorization 2) (test:WindowTest)
    (evenJ:Even J) (basecap:2*(J-10)*(34360432957*177481*2500000*26100000000)≤2^b)
    (logcap:b*2^(J-10-1)≤2^u) (cap:u+(J+28)+74+b*(2^(J-12)-1)≤threshold)
    (sf:n.factorization 2≤threshold → Squarefree (seed n)) (bad:¬Squarefree (seed n)) :
    J+2≤(ordinary n {65537,y}).card := by
  have order : ({65537,y}:Finset ℕ)={y,65537} := pair_comm _ _
  have spec : ∀p : ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by simpa only [←order] using h.repeats
  have known := base h
  have zd := FermatLowDirectPhase.divisible h.perfect spec h.lower h.upper (order ▸ known)
  have ey := even_iff_two_dvd.mpr ((by decide : 2∣4).trans y4)
  have ez := even_iff_two_dvd.mpr ((by decide : 2∣128).trans zd)
  have yl := h.lower
  obtain ⟨k,hk⟩ := FermatOutsideParity.even_card h.perfect (Nat.dvd_of_mem_primeFactors (binary h))
    h.repeats ne.symm (by decide) (by omega) known
  have card := card_sdiff_add_card_eq_card known
  have core10 : core.card=10 := by decide +kernel
  obtain ⟨kJ,hJ⟩:=evenJ
  by_contra! low
  exact bad (sf ((window h ne ey ez a48 test (by omega) basecap logcap).trans cap))

theorem thirty_six {n y m:ℕ} (h:Branch n y m) (ne:y≠65537) (y4:4∣n.factorization y)
    (a48:48≤n.factorization 2) (test:WindowTest)
    (sf:n.factorization 2≤478150708 → Squarefree (seed n)) (bad:¬Squarefree (seed n)) :
    36≤(ordinary n {65537,y}).card :=
  ramified_count (J:=34) (b:=114) (u:=30) h ne y4 a48 test (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) sf bad

theorem thirty_eight {n y m:ℕ} (h:Branch n y m) (ne:y≠65537) (y4:4∣n.factorization y)
    (a48:48≤n.factorization 2) (test:WindowTest)
    (sf:n.factorization 2≤1912602680 → Squarefree (seed n)) (bad:¬Squarefree (seed n)) :
    38≤(ordinary n {65537,y}).card :=
  ramified_count (J:=36) (b:=114) (u:=32) h ne y4 a48 test (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) sf bad

end FermatRamifiedRank

namespace FermatLowMultiplierCounts
open Finset FermatK4MultiplierWindow EarlierPairArithmetic.FermatActualExterior

theorem composite {n y m:ℕ} (h:Branch n y m) (ne:y≠65537) (y4:4∣n.factorization y)
    (a48:48≤n.factorization 2) (nonprime:¬m.Prime) : 26≤(ordinary n {65537,y}).card :=
  FermatCompositeTwentySix.composite h ne y4 a48 (fun v=>FermatBinaryLiftFinal.squarefree h (by omega)) nonprime

theorem triple {n y m p q r:ℕ} (h:Branch n y m) (ne:y≠65537) (y4:4∣n.factorization y)
    (a48:48≤n.factorization 2) (pp:p.Prime) (qp:q.Prime) (rp:r.Prime) (dvd:p*q*r∣m) :
    34≤(ordinary n {65537,y}).card :=
  FermatTripleThirtyFour.triple h ne y4 a48 (fun v=>FermatBinaryLiftFinal.squarefree h (by omega)) pp qp rp dvd

theorem nonsquarefree {n y m:ℕ} (h:Branch n y m) (ne:y≠65537) (y4:4∣n.factorization y)
    (a48:48≤n.factorization 2) (bad:¬Squarefree (2^n.factorization 2+1)) :
    36≤(ordinary n {65537,y}).card :=
  FermatRamifiedRank.thirty_six h ne y4 a48 (fun _=>FermatBinaryLiftTable.window)
    (fun v=>FermatBinaryLiftFinal.squarefree h (by omega)) bad

theorem nonsquarefree_thirty_eight {n y m:ℕ} (h:Branch n y m) (ne:y≠65537)
    (y4:4∣n.factorization y) (a48:48≤n.factorization 2) (bad:¬Squarefree (2^n.factorization 2+1)) :
    38≤(ordinary n {65537,y}).card :=
  FermatRamifiedRank.thirty_eight h ne y4 a48 (fun _=>FermatBinaryLiftTable.window)
    (fun v=>FermatExtendedSquarefreeWindow.squarefree h (by omega)) bad

end FermatLowMultiplierCounts
