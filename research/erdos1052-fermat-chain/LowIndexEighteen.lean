import ResidualOrdinaryCounts
import HighIndexOrdinaryWindows
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

/-! Product bound for a specified group of remaining abundance components.
A complementary component above every small-component threshold cannot be
selected during the recursion. No injectivity assumption is made on weights. -/
namespace UnitaryProtectedComponents
open Finset FermatAdaptiveSeparation

private theorem product_aux {ι : Type*} [DecidableEq ι] {w : ι→ℕ} (R k : ℕ) :
    ∀ (U T : Finset ι) (N d D : ℕ),T.card=k → T⊆U → U.card ≤ R → 0<d → d ≤ D →
      (∀p∈U,0<w p) → ratio N d*(∏p∈U,unit (w p))=2 →
      (∀p∈U,p∉T → (2*R*D)^(2^(k-1))<w p) →
      (∏p∈T,w p) ≤ (2*R*D)^(2^k-1) := by
  induction k with
  | zero =>
    intro U T N d D size _ _ _ _ _ _ _
    simp [card_eq_zero.mp size]
  | succ k ih =>
    intro U T N d D size sub cap dp dc pos perfect beyond
    obtain ⟨u,mu⟩ := card_pos.mp (show 0<T.card by omega)
    obtain ⟨v,mv,raw⟩ := UnitaryResidualComponents.first dp cap ⟨u,sub mu⟩ pos perfect
    let L:=2*R*D
    have limit : w v ≤ L := raw.trans (Nat.mul_le_mul_left _ dc)
    have rp : 0<R := (card_pos.mpr (show U.Nonempty from ⟨v,mv⟩)).trans_le cap
    have dpos := dp.trans_le dc
    have lp : 0<L := by dsimp [L]; positivity
    have mt : v∈T := by
      by_contra bad
      have hi := beyond v mv bad
      have power : L ≤ L^(2^((k+1)-1)) := by
        simpa only [pow_one] using Nat.pow_le_pow_right lp
          (show 1 ≤ 2^((k+1)-1) from Nat.one_le_two_pow)
      exact (not_lt_of_ge (limit.trans power)) hi
    have smaller : (T.erase v).card=k := by rw [card_erase_of_mem mt,size]; omega
    by_cases kz : k=0
    · have empty : T.erase v=∅ := card_eq_zero.mp (smaller.trans kz)
      have product := mul_prod_erase T w mt
      rw [empty,prod_empty,mul_one] at product
      rw [←product,kz]
      simpa only [Nat.zero_add,pow_one,Nat.reduceSub] using limit
    have next : ratio (N*(w v+1)) (d*w v)*(∏p∈U.erase v,unit (w p))=2 := by
      rw [←join dp (pos v mv),mul_assoc,mul_prod_erase U (fun p=>unit (w p)) mv]
      exact perfect
    have basecap : 2*R*(D*w v) ≤ L^2 := by
      rw [←Nat.mul_assoc]
      change L*w v ≤ L^2
      rw [pow_two]
      exact Nat.mul_le_mul_left _ limit
    have exp : 2*2^(k-1) = 2^k := by
      rw [show 2^k=2^(k-1+1) from congrArg (fun i:ℕ=>2^i) (by omega),pow_succ,Nat.mul_comm]
    have nextLarge (p : ι) (mp : p∈U.erase v) (outside : p∉T.erase v) :
        (2*R*(D*w v))^(2^(k-1)) < w p := by
      have bad : p∉T := fun h=>outside (mem_erase.mpr ⟨ne_of_mem_erase mp,h⟩)
      have h := beyond p (mem_of_mem_erase mp) bad
      change L^(2^k)<w p at h
      have b := Nat.pow_le_pow_left basecap (2^(k-1))
      rw [←pow_mul,exp] at b
      exact b.trans_lt h
    have bound := ih (U.erase v) (T.erase v) (N*(w v+1)) (d*w v) (D*w v)
      smaller (erase_subset_erase v sub) ((card_le_card (erase_subset v U)).trans cap)
      (Nat.mul_pos dp (pos v mv)) (Nat.mul_le_mul_right _ dc)
      (fun p mp=>pos p (mem_of_mem_erase mp)) next nextLarge
    calc (∏p∈T,w p)=w v*(∏p∈T.erase v,w p) := (mul_prod_erase T w mt).symm
         _ ≤ L*((L^2)^(2^k-1)) := Nat.mul_le_mul limit (bound.trans (Nat.pow_le_pow_left basecap _))
         _ = L^(2^(k+1)-1) := by
           rw [←pow_mul,←pow_succ']
           congr 1
           rw [pow_succ]
           have : 0<2^k := Nat.two_pow_pos _
           omega

theorem product {ι : Type*} [DecidableEq ι] {U T : Finset ι} {w : ι→ℕ} {N d D R : ℕ}
    (dp : 0<d) (dc : d ≤ D) (capacity : U.card ≤ R) (sub : T⊆U) (pos : ∀p∈U,0<w p)
    (perfect : ratio N d*(∏p∈U,unit (w p))=2)
    (beyond : ∀p∈U,p∉T → (2*R*D)^(2^(T.card-1))<w p) :
    (∏p∈T,w p) ≤ (2*R*D)^(2^T.card-1) :=
  product_aux R T.card U T N d D rfl sub capacity dp dc pos perfect beyond

theorem four {ι : Type*} [DecidableEq ι] {U : Finset ι} {w : ι→ℕ} {N d D : ℕ} {b z : ι}
    (dp : 0<d) (dc : d ≤ D) (size : U.card=6) (bm : b∈U) (zm : z∈U) (ne : b≠z)
    (pos : ∀p∈U,0<w p) (perfect : ratio N d*(∏p∈U,unit (w p))=2)
    (bl : (12*D)^8<w b) (zl : (12*D)^8<w z) :
    (∏p∈U\{b,z},w p) ≤ (12*D)^15 := by
  have sub : ({b,z}:Finset ι)⊆U := by
    intro p mp
    simp only [mem_insert,mem_singleton] at mp
    rcases mp with h|h
    · exact h ▸ bm
    · exact h ▸ zm
  have len := card_sdiff_add_card_eq_card sub
  rw [card_pair ne,size] at len
  have len4 : (U\{b,z}).card=4 := by omega
  have large (p : ι) (mp : p∈U) (outside : p∉U\{b,z}) :
      (2*6*D)^(2^((U\{b,z}).card-1))<w p := by
    rw [len4]
    change (12*D)^8<w p
    have either : p∈({b,z}:Finset ι) := by
      by_contra h
      exact outside (mem_sdiff.mpr ⟨mp,h⟩)
    simp only [mem_insert,mem_singleton] at either
    rcases either with rfl|rfl <;> assumption
  have bound := product dp dc (R:=6) size.le (T:=U\{b,z}) sdiff_subset pos perfect large
  rw [len4] at bound
  exact bound

end UnitaryProtectedComponents

/- The small-exponent alternative at 65537 contradicts the exact pair of
repeated primes. The large prime certificate and its two residue tests are
from the merged FermatSuccessors argument of @AlfredMelson (36d30bde8f). -/
namespace FermatLowThickExponent
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.FermatSuccessors

theorem thick {n y:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (spec:∀p:ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (yl:40423 ≤ y) (yh:y<17000000) (known:core⊆ordinary n {y,65537})
    (phase:n.factorization 65537%32=16 ∨ 128∣n.factorization 65537) :
    128 ≤ n.factorization 65537 := by
  have sq:=((spec 65537).mp (by simp)).2.2
  rcases phase with bad|dv
  · have miss:¬23∣n:=by
      intro yes
      have t:23∈ordinary n {y,65537}:=mem_filter.mpr
        ⟨mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,yes,hn.2.ne'⟩⟩,
          by simp [show 23≠y by omega]⟩
      have hit:=FermatCoreGap.gap hn spec known 23 t (by decide)
      exact (by decide : 23∉core) hit
    have h:=low_square hn sq bad prime38899171806337 (by decide) (by decide)
      (by decide : Nat.Coprime 23 2) (by decide) miss
    have rep:38899171806337∈({y,65537}:Finset ℕ):=(spec _).mpr ⟨prime38899171806337,by decide,h⟩
    simp only [mem_insert,mem_singleton] at rep
    omega
  · have pos:0<n.factorization 65537:=((spec 65537).mp (by simp)).1.factorization_pos_of_dvd hn.2.ne'
      ((dvd_pow_self 65537 (by decide : 2≠0)).trans sq)
    exact Nat.le_of_dvd pos dv

end FermatLowThickExponent

/- Abundance data for the two least ordinary primes outside the core
when the low branch has exactly sixteen ordinary primes. -/
namespace FermatLowPrefixData
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatBaseInterval FermatAdaptiveSeparation

theorem details {n y q r:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne:y≠65537)
    (yl:40423 ≤ y) (yh:y ≤ maximumY) (a48:48 ≤ n.factorization 2) (known:core⊆ordinary n {y,65537})
    (qm:q∈ordinary n {y,65537}\core) (rm:r∈ordinary n {y,65537}\insert q core)
    (qmin:∀v∈ordinary n {y,65537}\core,q ≤ v) (rmin:∀v∈ordinary n {y,65537}\insert q core,r ≤ v) :
    63463 ≤ q ∧ base q r ≤ target := by
  have small:=FermatCoreGap.gap hn spec known
  obtain ⟨x,xm,s,sm,xs,xc,sc,xmin,smin,row,⟨i,ip,d,dd,fac⟩,_⟩:=
    FermatTwelfthCandidatePair.pair hn two spec ne (by omega) (Or.inl ⟨rfl,yl⟩) a48 known small
  have xeq:x=q:=le_antisymm (xmin q qm) (qmin x xm)
  subst x
  have seq:s=r:=le_antisymm (smin r rm) (rmin s sm)
  subst s
  have qp:=(prime (mem_sdiff.mp qm).1).1
  have rp:=(prime (mem_sdiff.mp rm).1).1
  have out:r∈ordinary n {y,65537}\core:=mem_sdiff.mpr
    ⟨(mem_sdiff.mp rm).1,fun m=>(mem_sdiff.mp rm).2 (mem_insert_of_mem m)⟩
  have ql:63463 ≤ q:=by
    have h:=FermatTwelfthAbundance.first_floor (z:=65537) ((spec y).mp (by simp)).1 qp
      (by omega : 25000 ≤ y) (fun _=>yl) row
    simpa only [if_true] using h
  have pos:possible y q r:=⟨by omega,xs,FermatEleventhBoundary.residue hn two spec known q qm,
    FermatEleventhBoundary.residue hn two spec known r out,((spec y).mp (by simp)).1,qp,rp⟩
  have below:=FermatPrefixStrict.below hn two spec known qm rm
  simp only [if_true] at dd
  change q<177482 at xc
  exact ⟨ql,FermatBareCover.low yl yh (by omega) sc pos below row ip dd fac⟩

theorem estimate {n y q r:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne:y≠65537)
    (known:core⊆ordinary n {y,65537}) (qm:q∈ordinary n {y,65537}\core)
    (rm:r∈ordinary n {y,65537}\insert q core) :
    2*(1-∑p∈ordinary n {y,65537}\insert r (insert q core),1/(p:ℚ)) ≤
      base q r*unit (y^n.factorization y)*unit (65537^n.factorization 65537)*unit (2^n.factorization 2) := by
  let U:=insert r (insert q core)
  have sub:U⊆ordinary n {y,65537}:=insert_subset (mem_sdiff.mp rm).1 (insert_subset (mem_sdiff.mp qm).1 known)
  have pref:∏p∈U,unit p=base q r:=by
    have fixed:(∏p∈core,unit p)=(68719476736/34360432957:ℚ):=by decide +kernel
    unfold U
    rw [prod_insert (mem_sdiff.mp rm).2,prod_insert (mem_sdiff.mp qm).2,fixed]
    unfold unit base
    ring
  have eq:=FermatFinitePrefix.identity hn two spec ne sub
  unfold FermatFinitePrefix.oddPrefix at eq
  rw [←FermatFinitePrefix.prefix_ratio U (fun p hp=>(prime (sub hp)).1.pos),pref] at eq
  let A:=base q r*unit (y^n.factorization y)*unit (65537^n.factorization 65537)*unit (2^n.factorization 2)
  let X:=ordinary n {y,65537}\U
  have av:0 ≤ A:=by dsimp [A,base,unit]; positivity
  have bound:=FermatEleventhAbundance.tail_product (fun p:ℕ=>1/(p:ℚ)) X (fun p=>by positivity)
  have raw:=mul_le_mul_of_nonneg_left bound av
  change A*(∏p∈X,unit p)=2 at eq
  change A*((∏p∈X,unit p)*(1-∑p∈X,1/(p:ℚ))) ≤ A*1 at raw
  rw [←mul_assoc,eq,mul_one] at raw
  exact raw

end FermatLowPrefixData

/- At sixteen ordinary primes, the product of the first three primes
outside the core is bounded much more sharply than their individual caps. -/
namespace FermatLowTripleProduct
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatAdaptiveSeparation FermatBaseInterval

def W:ℕ := 2^34*4000000000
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
    (a48:48 ≤ n.factorization 2) (known:core⊆ordinary n {y,65537}) (size:(ordinary n {y,65537}).card=16)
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
  have countX:X.card=4:=by
    rw [show X=(ordinary n {y,65537}\insert r (insert q core)) from rfl,card_sdiff_of_subset sub,size]
    simp [(mem_sdiff.mp rm).2,(mem_sdiff.mp qm).2,cs]
  have harmonic : ∑p∈X,f p ≤ 4/(t:ℚ) := by
    calc _ ≤ ∑_p∈X,(1/(t:ℚ)):=sum_le_sum (fun p hp=>one_div_le_one_div_of_le
              (by exact_mod_cast tp) (by exact_mod_cast tmin p hp))
         _ = _ := by simp [countX]; ring
  have lower:=FermatThirteenthActual.abundance hn two spec ne (by omega) (by decide) a48 known qm rm margin
  change 1/1000000000 < ∑p∈X,f p at lower
  have lt:=lower.trans_le harmonic
  have tq:(0:ℚ)<t:=by exact_mod_cast tp
  have upperT:t ≤ 4000000000 := by
    have := (lt_div_iff₀ tq).mp lt
    have b:(t:ℚ)<4000000000:=by linarith only [this]
    exact_mod_cast b.le
  by_cases tiny:t ≤ 10000000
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
  have hh:∑p∈X,f p ≤ 4/10000000:=harmonic.trans (div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (by exact_mod_cast (show 10000000 ≤ t by omega)))
  have num:(68719476736/34360432957:ℚ)*pairCap*unit (40423^4)*unit (65537^16)*unit (2^48) <
      2*(1-4/10000000) := by decide +kernel
  have maxA:base q r*unit (y^n.factorization y)*unit (65537^n.factorization 65537)*unit (2^n.factorization 2) ≤
      (68719476736/34360432957:ℚ)*pairCap*unit (40423^4)*unit (65537^16)*unit (2^48):=by
    have un (v:ℕ):0 ≤ unit v:=add_nonneg zero_le_one (one_div_nonneg.mpr (Nat.cast_nonneg v))
    have bn:0 ≤ base q r:=mul_nonneg (mul_nonneg (by norm_num) (un q)) (un r)
    have p0:0 ≤ (68719476736/34360432957:ℚ)*pairCap:=bn.trans prod
    exact mul_le_mul (mul_le_mul (mul_le_mul prod byy (un _) p0) bzz (un _) (mul_nonneg p0 (un _)))
      bbb (un _) (mul_nonneg (mul_nonneg p0 (un _)) (un _))
  linarith only [ah,maxA,num,hh]

end FermatLowTripleProduct

/- In the low binary-index branch, retaining the binary component and the
high power of 65537 gives a product bound on the other four components.
It is incompatible with the two-adic mass required of the six exterior
ordinary primes when their first three have the stated product cap. -/
namespace FermatLowProtectedActual
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatFourteenthActual FermatResidualActual
open FermatAdaptiveSeparation (unit ratio)

def W : ℕ := 2^34*4000000000
def D : ℕ := 34360432957*W

private theorem ordinary_weight {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀u:ℕ,u∈S ↔ u.Prime ∧ u≠2 ∧ u^2∣n) (pm : p∈ordinary n S) : weight n p=p := by
  obtain ⟨pp,nt⟩ := prime pm
  have pos := pp.factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp pm).1))
  have no : ¬2 ≤ n.factorization p := fun h=>(mem_filter.mp pm).2
    ((spec p).mpr ⟨pp,nt,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  simp only [weight,show n.factorization p=1 by omega,pow_one]

theorem shape {n y q r t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne : y≠65537)
    (known : core⊆ordinary n {y,65537}) (qm : q∈ordinary n {y,65537}\core)
    (rm : r∈ordinary n {y,65537}\insert q core) (tm : t∈ordinary n {y,65537}\insert r (insert q core))
    (size : (ordinary n {y,65537}).card=16) :
    let V := ordinary n {y,65537}\C q r t
    rest n q r t=insert 2 (insert 65537 (insert y V)) ∧
    (rest n q r t).card=6 ∧ (rest n q r t)\{2,65537}=insert y V ∧ y∉V := by
  let P:=ordinary n {y,65537}
  let V:=P\C q r t
  have sub : C q r t⊆P := insert_subset (mem_sdiff.mp tm).1 (insert_subset (mem_sdiff.mp rm).1
    (insert_subset (mem_sdiff.mp qm).1 known))
  have ordinaryNot (p : ℕ) (mp : p∈P) : p≠2 ∧ p≠y ∧ p≠65537 := by
    obtain ⟨_,out⟩ := mem_filter.mp mp
    refine ⟨(prime mp).2,fun h=>out (by simp [h]),fun h=>out (by simp [h])⟩
  have isRep (p : ℕ) (h : p∈({y,65537}:Finset ℕ)) : p∈rest n q r t := by
    obtain ⟨pr,nt,dv⟩ := (spec p).mp h
    exact mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans dv,hn.2.ne'⟩,
      fun c=>(mem_filter.mp (sub c)).2 h⟩
  have yr := isRep y (by simp)
  have zr := isRep 65537 (by simp)
  have br := (prepare hn two spec known qm rm tm).1
  have yn : y≠2 := ((spec y).mp (by simp)).2.1
  have away (p : ℕ) (mp : p∈V) := ordinaryNot p (mem_sdiff.mp mp).1
  have outY : y∉V := fun m=>(away _ m).2.1 rfl
  have outZ : 65537∉insert y V := by
    intro m
    rcases mem_insert.mp m with e|v
    · exact ne e.symm
    · exact (away _ v).2.2 rfl
  have outB : 2∉insert 65537 (insert y V) := by
    intro m
    rcases mem_insert.mp m with e|m
    · omega
    rcases mem_insert.mp m with e|v
    · exact yn e.symm
    · exact (away _ v).1 rfl
  have rep : rest n q r t=insert 2 (insert 65537 (insert y V)) := by
    ext p
    constructor
    · intro m
      by_cases b : p=2
      · simp [b]
      by_cases z : p=65537
      · simp [z]
      by_cases u : p=y
      · simp [u]
      have inP : p∈P := mem_filter.mpr
        ⟨mem_erase.mpr ⟨b,(mem_sdiff.mp m).1⟩,by simp [u,z]⟩
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_sdiff.mpr ⟨inP,(mem_sdiff.mp m).2⟩)))
    · intro m
      simp only [mem_insert] at m
      rcases m with e|e|e|v
      · exact e ▸ br
      · exact e ▸ zr
      · exact e ▸ yr
      · exact mem_sdiff.mpr ⟨mem_of_mem_erase (mem_filter.mp (mem_sdiff.mp v).1).1,(mem_sdiff.mp v).2⟩
  have coreSize : core.card=10 := by decide +kernel
  have csize : (C q r t).card=13 := by
    simp [C,(mem_sdiff.mp tm).2,(mem_sdiff.mp rm).2,(mem_sdiff.mp qm).2,coreSize]
  have len := card_sdiff_add_card_eq_card sub
  have vs : V.card=3 := by change V.card+(C q r t).card=P.card at len; change P.card=16 at size; omega
  have diff : rest n q r t\{2,65537}=insert y V := by
    rw [rep]
    ext p
    simp only [mem_sdiff,mem_insert,mem_singleton]
    constructor
    · intro h
      tauto
    · intro h
      refine ⟨Or.inr (Or.inr h),?_⟩
      rcases h with e|v
      · subst p; exact fun bad=>bad.elim yn ne
      · exact fun bad=>bad.elim (away _ v).1 (away _ v).2.2
  exact ⟨rep,by rw [rep,card_insert_of_notMem outB,card_insert_of_notMem outZ,card_insert_of_notMem outY,vs],
    diff,outY⟩

set_option exponentiation.threshold 2000 in
set_option maxRecDepth 4096 in
theorem quartic {n y q r t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne : y≠65537)
    (yl : 40423 ≤ y) (yfour : 4 ≤ n.factorization y) (z128 : 128 ≤ n.factorization 65537)
    (ab : 1616 ≤ n.factorization 2)
    (known : core⊆ordinary n {y,65537}) (qm : q∈ordinary n {y,65537}\core)
    (rm : r∈ordinary n {y,65537}\insert q core) (tm : t∈ordinary n {y,65537}\insert r (insert q core))
    (size : (ordinary n {y,65537}).card=16) (bound : q*r*t ≤ W) :
    40423^4*(∏p∈ordinary n {y,65537}\C q r t,p) ≤ (12*D)^15 := by
  let V:=ordinary n {y,65537}\C q r t
  obtain ⟨rep,card,clean,yn⟩ := shape hn two spec ne known qm rm tm size
  obtain ⟨bm,_,pos,prodEq⟩ := prepare hn two spec known qm rm tm
  have zm : 65537∈rest n q r t := by rw [rep]; simp
  have qp := (prime (mem_sdiff.mp qm).1).1.pos
  have rp := (prime (mem_sdiff.mp rm).1).1.pos
  have tp := (prime (mem_sdiff.mp tm).1).1.pos
  have dp : 0<den q r t :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0<34360432957) qp) rp) tp
  have dc : den q r t ≤ D := by
    unfold den D
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 34360432957 bound
  have bl : (12*D)^8 < weight n 2 := (by decide +kernel : (12*D)^8 < 2^1616).trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) ab)
  have zl : (12*D)^8 < weight n 65537 := (by decide +kernel : (12*D)^8<65537^128).trans_le
    (Nat.pow_le_pow_right (by decide : 0<65537) z128)
  have control := UnitaryProtectedComponents.four dp dc card bm zm (by decide : (2:ℕ)≠65537) pos prodEq bl zl
  rw [clean,prod_insert yn] at control
  have equiv : (∏p∈V,weight n p)=∏p∈V,p :=
    prod_congr rfl (fun p mp=>ordinary_weight hn spec (mem_sdiff.mp mp).1)
  change weight n y*(∏p∈V,weight n p) ≤ (12*D)^15 at control
  rw [equiv] at control
  have ybound : 40423^4 ≤ weight n y := (Nat.pow_le_pow_left yl 4).trans
    (Nat.pow_le_pow_right (by omega : 0<y) yfour)
  exact (Nat.mul_le_mul_right _ ybound).trans control

private theorem exterior_shift {n y : ℕ} {X : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne : y≠65537)
    (sub : X⊆ordinary n {y,65537}) : (∏p∈X,(p+1)) ≤ 2*(∏p∈X,p) := by
  have below := FermatFinitePrefix.below hn two spec ne sub
  unfold FermatFinitePrefix.oddPrefix at below
  let A:=ratio (FermatFinitePrefix.num X) (FermatFinitePrefix.den X)
  have a0 : 0≤A := by dsimp [A,ratio]; positivity
  have unit1 (p : ℕ) : 1≤unit p := le_add_of_nonneg_right (by positivity)
  have precap : A<2 := ((le_mul_of_one_le_right a0 (unit1 _)).trans
    (le_mul_of_one_le_right (mul_nonneg a0 ((by norm_num : (0:ℚ)≤1).trans (unit1 _))) (unit1 _))).trans_lt below
  have dp : 0<FermatFinitePrefix.den X := prod_pos (fun p mp=>(prime (sub mp)).1.pos)
  have raw := (div_lt_iff₀ (by exact_mod_cast dp : (0:ℚ)<FermatFinitePrefix.den X)).mp precap
  exact le_of_lt (by exact_mod_cast raw)

private theorem diff_three {P K : Finset ℕ} {q r t : ℕ} :
    (P\K)\{q,r,t}=P\insert t (insert r (insert q K)) := by
  ext p
  simp only [mem_sdiff,mem_insert,mem_singleton]
  tauto

set_option exponentiation.threshold 2000 in
set_option maxRecDepth 4096 in
theorem close {n y q r t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne : y≠65537)
    (yl : 40423 ≤ y) (ey : Even (n.factorization y)) (ez : Even (n.factorization 65537))
    (yfour : 4 ≤ n.factorization y) (z128 : 128 ≤ n.factorization 65537) (ab : 1616 ≤ n.factorization 2)
    (known : core⊆ordinary n {y,65537}) (qm : q∈ordinary n {y,65537}\core)
    (rm : r∈ordinary n {y,65537}\insert q core) (tm : t∈ordinary n {y,65537}\insert r (insert q core))
    (size : (ordinary n {y,65537}).card=16) (bound : q*r*t ≤ W) : False := by
  let P:=ordinary n {y,65537}
  let X:=P\core
  let V:=P\C q r t
  let A:=∏p∈V,p
  have budget := quartic hn two spec ne yl yfour z128 ab known qm rm tm size bound
  change 40423^4*A ≤ (12*D)^15 at budget
  have mass := FermatFourOutside.mass hn two ne spec ey ez known
  have exp : n.factorization 2-37=∑p∈X,(p+1).factorization 2 := by
    change n.factorization 2=37+∑p∈X,(p+1).factorization 2 at mass
    omega
  have dyadic : 2^(n.factorization 2-37) ≤ ∏p∈X,(p+1) := by
    rw [exp,←prod_pow_eq_pow_sum]
    exact prod_le_prod (fun _ _=>Nat.zero_le _) (fun p _=>Nat.le_of_dvd (Nat.succ_pos p) (Nat.ordProj_dvd (p+1) 2))
  have carrier := exterior_shift hn two spec ne (show X⊆P from sdiff_subset)
  have rq : r≠q := fun h=>(mem_sdiff.mp rm).2 (mem_insert.mpr (Or.inl h))
  have tr : t≠r := fun h=>(mem_sdiff.mp tm).2 (mem_insert.mpr (Or.inl h))
  have tq : t≠q := fun h=>(mem_sdiff.mp tm).2 (mem_insert_of_mem (mem_insert.mpr (Or.inl h)))
  have rr : r∈X := mem_sdiff.mpr ⟨(mem_sdiff.mp rm).1,fun h=>(mem_sdiff.mp rm).2 (mem_insert_of_mem h)⟩
  have tt : t∈X := mem_sdiff.mpr ⟨(mem_sdiff.mp tm).1,fun h=>(mem_sdiff.mp tm).2 (mem_insert_of_mem (mem_insert_of_mem h))⟩
  have sub : ({q,r,t}:Finset ℕ)⊆X := by
    intro p mp
    simp only [mem_insert,mem_singleton] at mp
    rcases mp with h|h|h
    · exact h ▸ qm
    · exact h ▸ rr
    · exact h ▸ tt
  have restEq : X\{q,r,t}=V := diff_three
  have prefixProd := prod_sdiff (f:=fun p:ℕ=>p) sub
  rw [restEq,prod_insert (show q∉({r,t}:Finset ℕ) by simp [rq.symm,tq.symm]),prod_pair tr.symm] at prefixProd
  have count : (∏p∈X,p)=q*r*t*A := by
    rw [←prefixProd]
    change A*(q*(r*t))=q*r*t*A
    ring
  rw [count] at carrier
  have pow := Nat.pow_le_pow_right (by decide : 0<2) (show 1579 ≤ n.factorization 2-37 by omega)
  have upper := Nat.mul_le_mul_right (40423^4) ((pow.trans dyadic).trans carrier)
  have max := Nat.mul_le_mul (Nat.mul_le_mul_left 2 bound) budget
  have combine : 2^1579*40423^4 ≤ 2*W*(12*D)^15 := by
    calc _ ≤ (2*(q*r*t*A))*40423^4 := upper
         _ = (2*(q*r*t))*(40423^4*A) := by ac_rfl
         _ ≤ _ := max
  exact (not_le_of_gt (by decide +kernel : 2*W*(12*D)^15 < 2^1579*40423^4)) combine

end FermatLowProtectedActual

/- In the index-four branch, use the protected power of 65537 and
the two-adic mass to eliminate the remaining possibility of sixteen. -/
namespace FermatLowEighteen
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior

theorem low {n y:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne:y≠65537)
    (yl:40423 ≤ y) (yh:y<17000000) (ey:Even (n.factorization y))
    (ez:Even (n.factorization 65537)) (yfour:4 ≤ n.factorization y)
    (phase:n.factorization 65537%32=16 ∨ 128∣n.factorization 65537)
    (ab:1616 ≤ n.factorization 2) (known:core⊆ordinary n {y,65537}) :
    18 ≤ (ordinary n {y,65537}).card := by
  have hc:core.card=10:=by decide +kernel
  have cap:y ≤ FermatBaseInterval.maximumY:=by unfold FermatBaseInterval.maximumY; omega
  have z128:=FermatLowThickExponent.thick hn spec yl yh known phase
  have cnt:=FermatResidualCounts.counts hn two spec ne (by omega) cap (Or.inl ⟨rfl,yl,by omega⟩) known
  change 16 ≤ (ordinary n {y,65537}).card at cnt
  have ⟨k,hk⟩:=FermatOutsideParity.even_card hn two spec ne (by omega) (by decide) known
  have card:=card_sdiff_add_card_eq_card known
  by_contra! bad
  have size:(ordinary n {y,65537}).card=16:=by omega
  obtain ⟨q,qm,r,rm,t,tm,qr,rt,qc,rc,tc,qmin,rmin,tmin⟩:=
    FermatThirteenthComplete.first_three hn two spec ne (by omega) cap (Or.inl ⟨rfl,yl⟩) (by omega) known
  change q<177482 at qc
  change r≤2500000 at rc
  have bound:=FermatLowTripleProduct.product hn two spec ne yl cap yfour (by omega) (by omega)
    known size qm rm qr (by omega) rc qmin rmin (show 0<t by omega) tmin
  exact FermatLowProtectedActual.close hn two spec ne yl ey ez yfour z128 ab known qm rm tm size bound

end FermatLowEighteen

/- The exponent phase at 65537 follows directly from the ten ordinary
primes and the size of its repeated partner. The excluded-residue and
doubling lemmas here are imported from merged reduction #39881. -/
namespace FermatLowDirectPhase
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1 (excluded_residue lift_power_of_two)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.FermatSuccessors (low_square prime38899171806337)

theorem divisible {n y:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (spec:∀p:ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (yl:40423 ≤ y) (yh:y<17000000) (known:core⊆ordinary n {y,65537}) :
    128∣n.factorization 65537 := by
  obtain ⟨zp,_,sq⟩:=(spec 65537).mp (by simp)
  have zd:65537∣n:=(dvd_pow_self _ (by decide : 2≠0)).trans sq
  have absent (p:ℕ) (hp:p.Prime) (p2:p≠2) (pl:p<40423) (h:p∉core) : ¬p∣n:=by
    intro yes
    have m:p∈ordinary n {y,65537}:=mem_filter.mpr
      ⟨mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨hp,yes,hn.2.ne'⟩⟩,
       by simp [show p≠y by omega, show p≠65537 by omega]⟩
    exact h (FermatCoreGap.gap hn spec known p m (by omega))
  have block (d p:ℕ) (hp:p.Prime) (p2:p≠2) (pl:p<40423) (miss:p∉core) (cop:p.Coprime 2)
      (hd:p∣65537^d+1) : n.factorization 65537%(2*d)≠d:=
    excluded_residue hn zp zd cop hd (absent p hp p2 pl miss)
  have b1:=block 1 11 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b2:=block 2 8681 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b4:=block 4 17 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b8:=block 8 257 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b32:=block 32 1409 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have b64:=block 64 641 (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  have b16 : n.factorization 65537%32≠16:=by
    intro bad
    have h:=low_square hn sq bad prime38899171806337 (by decide) (by decide)
      (by decide : Nat.Coprime 23 2) (by decide) (absent 23 (by decide) (by decide) (by decide) (by decide))
    have rep:38899171806337∈({y,65537}:Finset ℕ):=(spec _).mpr ⟨prime38899171806337,by decide,h⟩
    simp only [mem_insert,mem_singleton] at rep
    omega
  have h2:=lift_power_of_two (by decide) (one_dvd _) b1
  have h4:=lift_power_of_two (by decide) h2 b2
  have h8:=lift_power_of_two (by decide) h4 b4
  have h16:=lift_power_of_two (by decide) h8 b8
  have h32:=lift_power_of_two (d:=16) (by decide) h16 b16
  have h64:=lift_power_of_two (by decide) h32 b32
  exact lift_power_of_two (by decide) h64 b64

theorem count {n y:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne:y≠65537)
    (yl:40423 ≤ y) (yh:y<17000000) (y4:4∣n.factorization y)
    (ab:1616 ≤ n.factorization 2) (known:core⊆ordinary n {y,65537}) :
    18 ≤ (ordinary n {y,65537}).card := by
  have z128:=divisible hn spec yl yh known
  obtain ⟨yp,_,sq⟩:=(spec y).mp (by simp)
  have pos:=yp.factorization_pos_of_dvd hn.2.ne' ((dvd_pow_self _ (by decide : 2≠0)).trans sq)
  apply FermatLowEighteen.low hn two spec ne yl yh
  · exact even_iff_two_dvd.mpr (dvd_trans (by decide : 2∣4) y4)
  · exact even_iff_two_dvd.mpr (dvd_trans (by decide : 2∣128) z128)
  · exact Nat.le_of_dvd pos y4
  · exact Or.inr z128
  · exact ab
  · exact known

end FermatLowDirectPhase
