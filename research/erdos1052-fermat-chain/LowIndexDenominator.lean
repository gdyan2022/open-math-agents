import LowIndexEighteen
import BinarySquarefreeBound

/-! Exact normalized denominator through the first two exterior ordinary
primes, followed by a bound for the third using six remaining terms. -/
namespace FermatNormalizedPrefix
open Finset FermatAdaptiveSeparation FermatBaseInterval EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior

def common (q r:ℕ) := (FermatBaseInterval.num q r).gcd (FermatBaseInterval.den q r)
def N (q r:ℕ) := FermatBaseInterval.num q r / common q r
def D (q r:ℕ) := FermatBaseInterval.den q r / common q r

theorem normalize {q r:ℕ} (qp:0<q) (rp:0<r) :
    0<D q r ∧ base q r=ratio (N q r) (D q r) := by
  have dp:0<FermatBaseInterval.den q r:=by unfold FermatBaseInterval.den; positivity
  have gp:0<common q r:=Nat.gcd_pos_of_pos_right _ dp
  have en:N q r*common q r=FermatBaseInterval.num q r:=Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have ed:D q r*common q r=FermatBaseInterval.den q r:=Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have pos:0<D q r:=by
    by_contra! e
    have z:D q r=0:=by omega
    rw [z,zero_mul] at ed
    omega
  refine ⟨pos,?_⟩
  have dn:(D q r:ℚ)≠0:=by exact_mod_cast pos.ne'
  have big:base q r=ratio (FermatBaseInterval.num q r) (FermatBaseInterval.den q r):=by
    unfold base ratio FermatBaseInterval.num FermatBaseInterval.den
    push_cast
    field_simp [show (q:ℚ)≠0 by exact_mod_cast qp.ne',show (r:ℚ)≠0 by exact_mod_cast rp.ne']
    <;> ring
  rw [big,←en,←ed]
  unfold ratio
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast gp.ne')

theorem successor {q r t:ℕ} (qp:0<q) (rp:0<r) (tp:0<t) :
    ratio (FermatFourteenthActual.num q r t) (FermatFourteenthActual.den q r t)=
      ratio (N q r*(t+1)) (D q r*t) := by
  have ed:D q r*common q r=FermatBaseInterval.den q r:=Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have en:N q r*common q r=FermatBaseInterval.num q r:=Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have gp:0<common q r:=Nat.gcd_pos_of_pos_right _ (by unfold FermatBaseInterval.den; positivity)
  change ratio (FermatBaseInterval.num q r*(t+1)) (FermatBaseInterval.den q r*t)=_
  rw [←en,←ed,mul_right_comm (N q r),mul_right_comm (D q r)]
  unfold ratio
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast gp.ne')

def cancellation (q:ℕ):ℕ:=if q=63463 then 7933 else 1

theorem weaken {q r t:ℕ} (qp:0<q) (rp:0<r)
    (cap:FermatBaseInterval.den q r*t ≤ 2^94*cancellation q) : D q r*t≤2^94 := by
  have dp:0<FermatBaseInterval.den q r:=by unfold FermatBaseInterval.den; positivity
  have cp:0<cancellation q:=by unfold cancellation; split <;> decide
  have div:cancellation q∣common q r:=by
    unfold cancellation
    split
    · rename_i h
      subst q
      apply Nat.dvd_gcd
      · exact dvd_mul_of_dvd_left (by decide : 7933∣68719476736*(63463+1)) _
      · exact dvd_mul_of_dvd_left (by decide : 7933∣34360432957*63463) _
    · exact one_dvd _
  have g:=Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ dp) div
  have ed:D q r*common q r=FermatBaseInterval.den q r:=Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have h: D q r*t*cancellation q ≤ 2^94*cancellation q:=calc
    _ = D q r*cancellation q*t := by ring
    _ ≤ D q r*common q r*t:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ g)
    _ = FermatBaseInterval.den q r*t := by rw [ed]
    _ ≤ _ := cap
  exact Nat.le_of_mul_le_mul_right h cp

end FermatNormalizedPrefix

/- Translate the reciprocal-mass bound into an integer bound at either
endpoint of a monotone interval of prime pairs. -/
namespace FermatDenominatorMonotone
open FermatBaseInterval

def den (q r:ℕ):ℕ:=34360432957*q*r
def halfNum (q r:ℕ):ℕ:=34359738368*(q+1)*(r+1)
def cap (q r:ℕ):ℕ:=
  if den q r≤halfNum q r then 26100000000 else min 26100000000 (9*den q r/(den q r-halfNum q r))

theorem repr {q r:ℕ} (qp:0<q) (rp:0<r) :
    base q r=2*(halfNum q r:ℚ)/(den q r:ℚ) := by
  unfold base halfNum den
  push_cast
  field_simp [show (q:ℚ)≠0 by exact_mod_cast qp.ne',show (r:ℚ)≠0 by exact_mod_cast rp.ne']
  <;> ring

theorem exceeds {q r:ℕ} (qp:0<q) (rp:0<r) (h:den q r≤halfNum q r) : 2≤base q r:=by
  have pos:0<den q r:=by unfold den; positivity
  rw [repr qp rp]
  apply (le_div_iff₀ (by exact_mod_cast pos)).mpr
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)

theorem third {q r ql rl t:ℕ} (qpos:0<ql) (rpos:0<rl) (lq:ql≤q) (lr:rl≤r)
    (maxT:t≤26100000000) (mass:(t:ℚ)*(2-base q r)≤18) : t≤cap ql rl := by
  unfold cap
  split
  · exact maxT
  · rename_i no
    have neg:halfNum ql rl<den ql rl:=by omega
    have pos:0<den ql rl:=by unfold den; positivity
    apply le_min maxT
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have cmp:=base_anti qpos rpos lq lr
    have lo:(t:ℚ)*(2-base ql rl)≤18:=(mul_le_mul_of_nonneg_left (sub_le_sub_left cmp 2) (Nat.cast_nonneg t)).trans mass
    rw [repr qpos rpos] at lo
    let D:=den ql rl
    let N:=halfNum ql rl
    change (t:ℚ)*(2-2*(N:ℚ)/(D:ℚ))≤18 at lo
    have dp:(0:ℚ)<D:=by exact_mod_cast pos
    have norm:(t:ℚ)*(2-2*(N:ℚ)/(D:ℚ))=2*((t:ℚ)*((D:ℚ)-N))/D:=by field_simp <;> ring
    have cross:=(div_le_iff₀ dp).mp (norm ▸ lo)
    have b:(t:ℚ)*((D:ℚ)-N)≤9*(D:ℚ):=by linarith only [cross]
    have sub:((D-N:ℕ):ℚ)=(D:ℚ)-N:=Nat.cast_sub (by exact neg.le)
    rw [←sub] at b
    exact_mod_cast b

end FermatDenominatorMonotone

/- The 400 integer comparisons bounding the reduced abundance denominator
after three exterior ordinary primes, when there are eight exterior primes.
The affine forms come from the earlier eleventh and twelfth prime windows. -/
namespace FermatEighteenDenTable
open FermatBaseInterval

def qLines : List Line :=
  [.fixed 63463, .fixed 131071, .fixed 155383,
   .shift 1 .variableY, .shift 2 .variableY]

def rLines : List Line :=
  [.fixed 131071, .fixed 524287, .fixed 1015423, .fixed 155383, .fixed 262147] ++
  ([Line.variableY, Line.shift 1 .variableY, Line.shift 2 .variableY]).flatMap
    (fun d => ([1,2,3,4,5] : List ℕ).map (fun i => Line.shift i d))

def bands : List (ℕ × ℕ) :=
  [(40423,49999),(50000,89999),(90000,499999),(500000,16999999)]

def denom (q r : ℕ) : ℕ := 34360432957*q*r
def numer (q r : ℕ) : ℕ := 34359738368*(q+1)*(r+1)
def thirdTop (q r : ℕ) : ℕ :=
  if denom q r ≤ numer q r then 26100000000
  else min 26100000000 (9*denom q r/(denom q r-numer q r))
def cancel (Q : Line) : ℕ := if Q=Line.fixed 63463 then 7933 else 1

def Good (Q R : Line) (l h : ℕ) : Prop :=
  let ql := Q.atY l
  let rl := R.atY l
  let qh := min 177481 (Q.atY h)
  let rh := min 2500000 (R.atY h)
  177481 < ql ∨ 2500000 < rl ∨ rh ≤ ql ∨ Q = R ∨
    denom qh rh ≤ numer qh rh ∨ thirdTop ql rl ≤ rl ∨
    denom qh rh * thirdTop ql rl < 2^94 * cancel Q

instance (Q R : Line) (l h : ℕ) : Decidable (Good Q R l h) := by
  unfold Good
  infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem table :
    qLines.all (fun Q => rLines.all (fun R =>
      bands.all (fun s => decide (Good Q R s.1 s.2)))) = true := by
  decide +kernel

theorem checked {Q R : Line} {l h : ℕ} (hq : Q∈qLines) (hr : R∈rLines)
    (hb : (l,h)∈bands) : Good Q R l h := by
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp table Q hq) R hr) (l,h) hb)

end FermatEighteenDenTable

/- Transfer the finite endpoint comparisons to each actual pair and its
third exterior prime. -/
namespace FermatDenTableTransfer
open FermatBaseInterval FermatEighteenDenTable

theorem band {y:ℕ} (yl:40423≤y) (yh:y<17000000) :
    ∃l,∃h,(l,h)∈bands ∧ 40423≤l ∧ l≤y ∧ y≤h := by
  by_cases a:y<50000
  · exact ⟨40423,49999,by decide,by decide,yl,by omega⟩
  by_cases b:y<90000
  · exact ⟨50000,89999,by decide,by decide,by omega,by omega⟩
  by_cases c:y<500000
  · exact ⟨90000,499999,by decide,by decide,by omega,by omega⟩
  exact ⟨500000,16999999,by decide,by decide,by omega,by omega⟩

theorem interval {Q R:Line} {y l h q r t:ℕ} (qm:Q∈qLines) (rm:R∈rLines)
    (bm:(l,h)∈bands) (bl:40423≤l) (yl:l≤y) (yh:y≤h) (qeq:q=Q.atY y) (req:r=R.atY y)
    (qc:q≤177481) (rc:r≤2500000) (tc:t≤26100000000) (qr:q<r) (rt:r<t)
    (below:base q r<2) (mass:(t:ℚ)*(2-base q r)≤18) :
    FermatBaseInterval.den q r*t ≤ 2^94*FermatNormalizedPrefix.cancellation q := by
  let ql:=Q.atY l
  let rl:=R.atY l
  let qh:=min 177481 (Q.atY h)
  let rh:=min 2500000 (R.atY h)
  have lq:ql≤q:=qeq ▸ Q.mono yl
  have lr:rl≤r:=req ▸ R.mono yl
  have hq:q≤qh:=le_min qc (qeq ▸ Q.mono yh)
  have hr:r≤rh:=le_min rc (req ▸ R.mono yh)
  have q0:∀v∈qLines,0<Line.atY v 40423:=by decide +kernel
  have r0:∀v∈rLines,0<Line.atY v 40423:=by decide +kernel
  have qp:0<ql:=(q0 Q qm).trans_le (Q.mono bl)
  have rp:0<rl:=(r0 R rm).trans_le (R.mono bl)
  have top:t≤thirdTop ql rl:=FermatDenominatorMonotone.third qp rp lq lr tc mass
  have good:=checked qm rm bm
  change 177481<ql ∨ 2500000<rl ∨ rh≤ql ∨ Q=R ∨ denom qh rh≤numer qh rh ∨
    thirdTop ql rl≤rl ∨ denom qh rh*thirdTop ql rl<2^94*cancel Q at good
  rcases good with bad|bad|bad|e|high|bad|ok
  · omega
  · omega
  · omega
  · subst R; omega
  · have large:=FermatDenominatorMonotone.exceeds (qp.trans_le (lq.trans hq)) (rp.trans_le (lr.trans hr)) high
    exact False.elim ((not_le_of_gt below) (large.trans (base_anti (qp.trans_le lq) (rp.trans_le lr) hq hr)))
  · omega
  · have cc:cancel Q≤FermatNormalizedPrefix.cancellation q:=by
      unfold cancel FermatNormalizedPrefix.cancellation
      by_cases e:Q=Line.fixed 63463
      · subst Q; simp [qeq]
      · simp only [if_neg e]; split <;> decide
    have d:FermatBaseInterval.den q r≤denom qh rh:=
      Nat.mul_le_mul (Nat.mul_le_mul_left 34360432957 hq) hr
    exact (Nat.mul_le_mul d top).trans (ok.le.trans (Nat.mul_le_mul_left _ cc))

end FermatDenTableTransfer

/- After the first twelve ordinary primes in an eighteen-prime branch,
at most nine components remain. Each is at least the thirteenth prime. -/
namespace FermatNineResidual
open Finset FermatAdaptiveSeparation FermatBaseInterval EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior
open FermatResidualActual FermatFourteenthActual

theorem mass {n y q r t:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (yl:40423≤y) (ey:4≤n.factorization y) (ez:16≤n.factorization 65537)
    (a48:48≤n.factorization 2) (known:core⊆ordinary n {y,65537}) (size:(ordinary n {y,65537}).card=18)
    (qm:q∈ordinary n {y,65537}\core) (rm:r∈ordinary n {y,65537}\insert q core)
    (tm:t∈ordinary n {y,65537}\insert r (insert q core)) (tc:t≤26100000000)
    (tmin:∀p∈ordinary n {y,65537}\insert r (insert q core),t≤p) :
    (t:ℚ)*(2-base q r)≤18 := by
  obtain ⟨_,bound,pos,eq⟩:=prepare hn two spec known qm rm tm
  have tp:=(prime (mem_sdiff.mp tm).1).1.pos
  let U:=rest n q r t
  let V:=insert t U
  let w:=fun p:ℕ=>if p=t then t else weight n p
  have notin:t∉U:=fun m=>(mem_sdiff.mp m).2 (mem_insert_self t _)
  have bigger {p:ℕ} (mem:p∈U) : t≤weight n p:=by
    obtain ⟨pm,pout⟩:=mem_sdiff.mp mem
    by_cases b:p=2
    · subst p
      exact (tc.trans (by decide +kernel : 26100000000≤2^48)).trans (Nat.pow_le_pow_right (by decide) a48)
    by_cases z:p=65537
    · subst p
      exact (tc.trans (by decide +kernel : 26100000000≤65537^16)).trans (Nat.pow_le_pow_right (by decide) ez)
    by_cases yy:p=y
    · subst p
      exact (tc.trans (by decide +kernel : 26100000000≤40423^4)).trans
        ((Nat.pow_le_pow_left yl 4).trans (Nat.pow_le_pow_right (by omega) ey))
    have mo:p∈ordinary n {y,65537}:=mem_filter.mpr ⟨mem_erase.mpr ⟨b,pm⟩,by simp [yy,z]⟩
    have tl:=tmin p (mem_sdiff.mpr ⟨mo,fun hit=>pout (mem_insert_of_mem hit)⟩)
    have non:=Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors pm) hn.2.ne' (Nat.dvd_of_mem_primeFactors pm)
    have pw : p^1≤p^n.factorization p := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors pm).pos non
    exact tl.trans (by simpa only [weight,pow_one] using pw)
  have gw {p:ℕ} (m:p∈V) : t≤w p:=by
    rcases mem_insert.mp m with h|h
    · simp [w,h]
    · have ne:p≠t:=fun e=>notin (e ▸ h)
      simpa only [w,if_neg ne] using bigger h
  have count:V.card≤9:=by
    have h:=card_insert_le t U
    change U.card+10≤_ at bound
    rw [size] at bound
    change (insert t U).card≤9
    omega
  have prod:base q r*(∏p∈V,unit (w p))=2:=by
    have pw:(∏p∈U,unit (w p))=∏p∈U,unit (weight n p):=prod_congr rfl (fun p hp=>by
      simp [w,show p≠t from fun e=>notin (e ▸ hp)])
    have br:base q r*unit t=ratio (FermatFourteenthActual.num q r t) (FermatFourteenthActual.den q r t):=by
      unfold base
      change ratio 68719476736 34360432957*unit q*unit r*unit t=_
      have qp:=(prime (mem_sdiff.mp qm).1).1.pos
      have rp:=(prime (mem_sdiff.mp rm).1).1.pos
      have kpos:0<34360432957*q:=Nat.mul_pos (by decide) qp
      rw [join (by decide) qp,join kpos rp,join (Nat.mul_pos kpos rp) tp]
      rfl
    rw [show V=insert t U from rfl,prod_insert notin,pw,show w t=t by simp [w],←mul_assoc,br]
    exact eq
  have mass:=FermatEleventhAbundance.tail_product (fun p=>1/(w p:ℚ)) V
    (fun p=>one_div_nonneg.mpr (Nat.cast_nonneg _))
  have bnn:0≤base q r:=by
    unfold base
    exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg zero_le_one (one_div_nonneg.mpr (Nat.cast_nonneg _))))
      (add_nonneg zero_le_one (one_div_nonneg.mpr (Nat.cast_nonneg _)))
  have a:=mul_le_mul_of_nonneg_left mass bnn
  change base q r*((∏p∈V,unit (w p))*(1-∑p∈V,1/(w p:ℚ)))≤base q r*1 at a
  rw [←mul_assoc,prod,mul_one] at a
  have tq:(0:ℚ)<t:=by exact_mod_cast tp
  have upper:(∑p∈V,1/(w p:ℚ))≤9/(t:ℚ):=calc
    _ ≤ ∑_p∈V,1/(t:ℚ):=sum_le_sum (fun p hp=>one_div_le_one_div_of_le tq (by exact_mod_cast gw hp))
    _ = (V.card:ℚ)/t := by simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast count) tq.le
  have endp:2-base q r≤18/(t:ℚ):=by
    rw [show 18/(t:ℚ)=2*(9/(t:ℚ)) by ring]
    linarith only [a,upper]
  simpa only [mul_comm] using (le_div_iff₀ tq).mp endp

end FermatNineResidual

/- The actual first three exterior primes in the eighteen-prime case
have normalized prefix denominator at most 2^94. -/
namespace FermatDenominatorActual
open Finset FermatBaseInterval FermatEighteenDenTable EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior
open FermatTwelfthOneParameter FermatTwelfthFixedRows

private theorem first_form {q y:ℕ} (row:q=63463 ∨ q=131071 ∨ q=155383 ∨ q=2*y-1 ∨ q=4*y-1) :
    ∃Q∈qLines,q=Line.atY Q y := by
  rcases row with e|e|e|e|e
  · exact ⟨.fixed 63463,by decide,by simpa using e⟩
  · exact ⟨.fixed 131071,by decide,by simpa using e⟩
  · exact ⟨.fixed 155383,by decide,by simpa using e⟩
  · exact ⟨.shift 1 .variableY,by decide,by simpa using e⟩
  · exact ⟨.shift 2 .variableY,by decide,by simpa using e⟩

private theorem second_form {r d i y:ℕ} (ip:0 < i) (eq:r+1=2^i*d)
    (rows:(d,r)∈lowRows ∨ (d∈lowVariable y ∧ i≤5)) :
    ∃R∈rLines,r=Line.atY R y := by
  rcases rows with fixed|⟨var,small⟩
  · simp only [lowRows,mem_insert,mem_singleton,Prod.mk.injEq] at fixed
    rcases fixed with ⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩|⟨_,e⟩
    · exact ⟨.fixed 131071,by decide,by simpa using e⟩
    · exact ⟨.fixed 524287,by decide,by simpa using e⟩
    · exact ⟨.fixed 1015423,by decide,by simpa using e⟩
    · exact ⟨.fixed 155383,by decide,by simpa using e⟩
    · exact ⟨.fixed 262147,by decide,by simpa using e⟩
  · have choose:∃L∈([Line.variableY,Line.shift 1 .variableY,Line.shift 2 .variableY]:List Line),d=L.atY y:=by
      simp only [lowVariable,mem_insert,mem_singleton] at var
      rcases var with e|e|e
      · exact ⟨.variableY,by decide,by simpa using e⟩
      · exact ⟨.shift 1 .variableY,by decide,by simpa using e⟩
      · exact ⟨.shift 2 .variableY,by decide,by simpa using e⟩
    obtain ⟨L,Lm,de⟩:=choose
    have im:i∈([1,2,3,4,5]:List ℕ):=by simp; omega
    refine ⟨.shift i L,List.mem_append_right _ (List.mem_flatMap.mpr ⟨L,Lm,List.mem_map.mpr ⟨i,im,rfl⟩⟩),?_⟩
    rw [Line.at_shift,←de]; omega

theorem bound {n y q r t:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne:y≠65537)
    (yl:40423≤y) (yh:y<17000000) (ey:4≤n.factorization y) (ez:16≤n.factorization 65537)
    (a48:48≤n.factorization 2) (known:core⊆ordinary n {y,65537}) (size:(ordinary n {y,65537}).card=18)
    (qm:q∈ordinary n {y,65537}\core) (rm:r∈ordinary n {y,65537}\insert q core)
    (tm:t∈ordinary n {y,65537}\insert r (insert q core)) (rt:r<t) (tc:t≤26100000000)
    (qmin:∀p∈ordinary n {y,65537}\core,q≤p)
    (rmin:∀p∈ordinary n {y,65537}\insert q core,r≤p)
    (tmin:∀p∈ordinary n {y,65537}\insert r (insert q core),t≤p) :
    FermatNormalizedPrefix.D q r*t≤2^94 := by
  obtain ⟨x,xm,s,sm,xs,xc,sc,xmin,smin,row,⟨i,ip,d,dd,eq⟩,_⟩:=
    FermatTwelfthCandidatePair.pair hn two spec ne (by omega) (Or.inl ⟨rfl,yl⟩) a48 known (FermatCoreGap.gap hn spec known)
  have xq:x=q:=le_antisymm (xmin q qm) (qmin x xm)
  subst x
  have sr:s=r:=le_antisymm (smin r rm) (rmin s sm)
  subst s
  change q<177482 at xc
  change r≤2500000 at sc
  simp only [if_true] at dd
  have rp:=(prime (mem_sdiff.mp rm).1).1
  have out:r∈ordinary n {y,65537}\core:=mem_sdiff.mpr ⟨(mem_sdiff.mp rm).1,fun m=>(mem_sdiff.mp rm).2 (mem_insert_of_mem m)⟩
  have fl:63463≤q:=by rcases row with e|e|e|e|e <;> omega
  have rows:=low_list rp (FermatEleventhBoundary.residue hn two spec known r out) yl fl xs sc row ip dd eq
  obtain ⟨Q,Qm,qeq⟩:=first_form row
  obtain ⟨R,Rm,req⟩:=second_form ip eq rows
  obtain ⟨l,h,bm,bl,ly,hy⟩:=FermatDenTableTransfer.band yl yh
  have mass:=FermatNineResidual.mass hn two spec yl ey ez a48 known size qm rm tm tc tmin
  have below:=FermatPrefixStrict.below hn two spec known qm rm
  exact FermatNormalizedPrefix.weaken (prime (mem_sdiff.mp qm).1).1.pos rp.pos
    (FermatDenTableTransfer.interval Qm Rm bm bl ly hy qeq req (by omega) sc tc xs rt below mass)

end FermatDenominatorActual

/- At eighteen ordinary primes, the product of the first three primes
outside the core is bounded much more sharply than their individual caps. -/
namespace FermatLowTripleProduct18
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatAdaptiveSeparation FermatBaseInterval

def W:ℕ := 2^67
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
    (a48:48 ≤ n.factorization 2) (known:core⊆ordinary n {y,65537}) (size:(ordinary n {y,65537}).card=18)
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
  have countX:X.card=6:=by
    rw [show X=(ordinary n {y,65537}\insert r (insert q core)) from rfl,card_sdiff_of_subset sub,size]
    simp [(mem_sdiff.mp rm).2,(mem_sdiff.mp qm).2,cs]
  have harmonic : ∑p∈X,f p ≤ 6/(t:ℚ) := by
    calc _ ≤ ∑_p∈X,(1/(t:ℚ)):=sum_le_sum (fun p hp=>one_div_le_one_div_of_le
              (by exact_mod_cast tp) (by exact_mod_cast tmin p hp))
         _ = _ := by simp [countX]; ring
  have lower:=FermatThirteenthActual.abundance hn two spec ne (by omega) (by decide) a48 known qm rm margin
  change 1/1000000000 < ∑p∈X,f p at lower
  have lt:=lower.trans_le harmonic
  have tq:(0:ℚ)<t:=by exact_mod_cast tp
  have upperT:t ≤ 6000000000 := by
    have := (lt_div_iff₀ tq).mp lt
    have b:(t:ℚ)<6000000000:=by linarith only [this]
    exact_mod_cast b.le
  by_cases tiny:t ≤ 15000000
  · exact (Nat.mul_le_mul (Nat.mul_le_mul qb rb) tiny).trans (by decide +kernel)
  by_cases small:q*r ≤ 2^34
  · exact (Nat.mul_le_mul small upperT).trans (by decide +kernel)
  have prod:=pair_limit floor qr.le (le_of_lt (Nat.lt_of_not_ge small))
  have byy:=unit_le (by positivity : 0<(40423:ℕ)^4) ((Nat.pow_le_pow_left yl 4).trans
    (Nat.pow_le_pow_right (by omega : 0<y) ey))
  have bzz:=unit_le (by positivity : 0<(65537:ℕ)^16) (Nat.pow_le_pow_right (by norm_num : 0<65537) ez)
  have bbb:=unit_le (by positivity : 0<(2:ℕ)^48) (Nat.pow_le_pow_right (by decide : 0<2) a48)
  have ah:=FermatLowPrefixData.estimate hn two spec ne known qm rm
  change 2*(1-∑p∈X,f p) ≤ _ at ah
  have hh:∑p∈X,f p ≤ 6/15000000:=harmonic.trans (div_le_div_of_nonneg_left (by norm_num)
    (by norm_num) (by exact_mod_cast (show 15000000 ≤ t by omega)))
  have num:(68719476736/34360432957:ℚ)*pairCap*unit (40423^4)*unit (65537^16)*unit (2^48) <
      2*(1-6/15000000) := by decide +kernel
  have maxA:base q r*unit (y^n.factorization y)*unit (65537^n.factorization 65537)*unit (2^n.factorization 2) ≤
      (68719476736/34360432957:ℚ)*pairCap*unit (40423^4)*unit (65537^16)*unit (2^48):=by
    have un (v:ℕ):0 ≤ unit v:=add_nonneg zero_le_one (one_div_nonneg.mpr (Nat.cast_nonneg v))
    have bn:0 ≤ base q r:=mul_nonneg (mul_nonneg (by norm_num) (un q)) (un r)
    have p0:0 ≤ (68719476736/34360432957:ℚ)*pairCap:=bn.trans prod
    exact mul_le_mul (mul_le_mul (mul_le_mul prod byy (un _) p0) bzz (un _) (mul_nonneg p0 (un _)))
      bbb (un _) (mul_nonneg (mul_nonneg p0 (un _)) (un _))
  linarith only [ah,maxA,num,hh]

end FermatLowTripleProduct18
