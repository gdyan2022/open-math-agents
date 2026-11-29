import ThirteenthOrdinaryPrime
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R1

/-! Denominator separation for a rational partial abundance with two possible
small additional components. The binary component has a known large denominator. -/
namespace FermatAdaptiveSeparation

def ratio (n d:ℕ) : ℚ := (n:ℚ)/(d:ℚ)
def unit (u:ℕ) : ℚ := 1+1/(u:ℚ)
def level (D:ℕ) := 16*D*D
def margin (D:ℕ) : ℚ := 2*(1-1/(4*(D:ℚ)))

theorem level_grows {D:ℕ} (pos:0<D) : D ≤ level D := by unfold level; nlinarith
theorem level_pos {D:ℕ} (pos:0<D) : 0<level D := pos.trans_le (level_grows pos)
theorem margin_mono {D E:ℕ} (pos:0<D) (le:D ≤ E) : margin D ≤ margin E := by
  have dp:(0:ℚ)<D:=by exact_mod_cast pos
  have qr:(D:ℚ) ≤ E:=by exact_mod_cast le
  have inv:=one_div_le_one_div_of_le (by positivity : (0:ℚ)<4*(D:ℚ)) (by linarith : 4*(D:ℚ) ≤ 4*(E:ℚ))
  unfold margin
  linarith

theorem gap {n d D:ℕ} (dp:0<d) (dc:d ≤ D) (h:ratio n d<2) : ratio n d ≤ 2-1/(D:ℚ) := by
  have q:(0:ℚ)<d:=by exact_mod_cast dp
  unfold ratio at h ⊢
  have x:= (div_lt_iff₀ q).mp h
  have nx:n<2*d:=by exact_mod_cast x
  have u : (n:ℚ)+1 ≤ 2*(d:ℚ):=by exact_mod_cast (show n+1 ≤ 2*d by omega)
  have step : (n:ℚ)/(d:ℚ) ≤ 2-1/(d:ℚ):=by
    apply (div_le_iff₀ q).mpr
    field_simp [q.ne'] at *
    linarith
  exact step.trans (sub_le_sub_left (one_div_le_one_div_of_le q (by exact_mod_cast dc : (d:ℚ) ≤ D)) 2)

theorem stop {n d D:ℕ} {f g h:ℚ} (dp:0<d) (dc:d ≤ D) (below:ratio n d<2)
    (fn:0 ≤ f) (gn:0 ≤ g) (hn:0 ≤ h)
    (fc:f ≤ 1+1/(16*(D:ℚ))) (gc:g ≤ 1+1/(16*(D:ℚ))) (hc:h ≤ 1+1/(16*(D:ℚ))) :
    ratio n d*f*g*h ≤ margin D := by
  have Dp:(0:ℚ)<D:=by exact_mod_cast dp.trans_le dc
  have Do:(1:ℚ) ≤ D:=by exact_mod_cast dp.trans_le dc
  let x:ℚ:=1/(16*(D:ℚ))
  have xp:0 ≤ x:=by dsimp [x]; positivity
  have xs:x ≤ 1/16:=by dsimp [x]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have xD:x*(16*(D:ℚ))=1:=by dsimp [x]; field_simp
  have cube:(1+x)^3 ≤ 1+4*x:=by
    have h1:=mul_le_mul_of_nonneg_right xs xp
    have h2:=mul_le_mul_of_nonneg_right h1 xp
    nlinarith only [h1,h2,xp]
  have t:=gap dp dc below
  have iq:1/(D:ℚ)=16*x:=by dsimp [x]; field_simp
  have mu:1/(4*(D:ℚ))=4*x:=by dsimp [x]; field_simp <;> norm_num
  rw [iq] at t
  have rn:0 ≤ ratio n d:=by unfold ratio; positivity
  calc
    ratio n d*f*g*h  ≤  ratio n d*(1+x)*(1+x)*(1+x) := by gcongr
    _ = ratio n d*(1+x)^3 := by ring
    _  ≤  (2-16*x)*(1+4*x) := mul_le_mul t cube (by positivity) (by linarith)
    _  ≤  margin D := by unfold margin; rw [mu]; nlinarith [sq_nonneg x]

theorem unit_large {u D:ℕ} (dp:0<D) (big:16*D ≤ u) : unit u ≤ 1+1/(16*(D:ℚ)) := by
  unfold unit
  exact add_le_add_right (one_div_le_one_div_of_le (by exact_mod_cast (show 0<16*D by omega))
    (by exact_mod_cast big)) 1

theorem join {n d u:ℕ} (dp:0<d) (up:0<u) :
    ratio n d*unit u=ratio (n*(u+1)) (d*u) := by
  unfold ratio unit
  push_cast
  field_simp [show (d:ℚ)≠0 by exact_mod_cast dp.ne',show (u:ℚ)≠0 by exact_mod_cast up.ne'] <;> ring

theorem one_free {n d D u v b:ℕ} (dp:0<d) (dc:d ≤ D) (up:0<u)
    (vlarge:16*level D ≤ v) (blarge:16*level D ≤ b)
    (below:ratio n d*unit u<2) : ratio n d*unit u*unit v*unit b ≤ margin (level D) := by
  have Dp:=dp.trans_le dc
  have E:=level_pos Dp
  have vc:=unit_large E vlarge
  have bc:=unit_large E blarge
  have rn:0 ≤ ratio n d:=by unfold ratio; positivity
  have un:1 ≤ unit u:=by unfold unit; exact le_add_of_nonneg_right (by positivity)
  have vn:0 ≤ unit v:=by unfold unit; positivity
  have bn:0 ≤ unit b:=by unfold unit; positivity
  by_cases gu:16*D ≤ u
  · have b0:ratio n d<2:=(le_mul_of_one_le_right rn un).trans_lt below
    have v0:16*D ≤ v:= (Nat.mul_le_mul_left 16 (level_grows Dp)).trans vlarge
    have b0':16*D ≤ b:= (Nat.mul_le_mul_left 16 (level_grows Dp)).trans blarge
    exact (stop dp dc b0 (by linarith) vn bn (unit_large Dp gu) (unit_large Dp v0)
      (unit_large Dp b0')).trans (margin_mono Dp (level_grows Dp))
  · have next:d*u ≤ level D:=by unfold level; nlinarith [Nat.mul_le_mul dc (le_of_lt (Nat.lt_of_not_ge gu))]
    rw [join dp up] at below ⊢
    simpa using stop (Nat.mul_pos dp up) next below vn bn (by norm_num : (0:ℚ) ≤ 1) vc bc (le_add_of_nonneg_right (by positivity))

theorem two_free {n d D u v b:ℕ} (dp:0<d) (dc:d ≤ D) (up:0<u) (vp:0<v)
    (blarge:16*level (level D) ≤ b) (below:ratio n d*unit u*unit v<2) :
    ratio n d*unit u*unit v*unit b ≤ margin (level (level D)) := by
  have Dp:=dp.trans_le dc
  have step:=level_grows Dp
  have E:=level_pos Dp
  have step2:=level_grows E
  have rn:0 ≤ ratio n d:=by unfold ratio; positivity
  have one (x:ℕ) : 1 ≤ unit x:=by unfold unit; exact le_add_of_nonneg_right (by positivity)
  have nn (x:ℕ) : 0 ≤ unit x:=(by norm_num : (0:ℚ) ≤ 1).trans (one x)
  have peel (x y:ℕ) (xp:0<x) (yp:0<y) (xp':x<16*D)
      (small:ratio n d*unit x*unit y<2) :
      ratio n d*unit x*unit y*unit b ≤ margin (level (level D)) := by
    have cap : d*x ≤ level D := by unfold level; nlinarith [Nat.mul_le_mul dc xp'.le]
    rw [join dp xp] at small ⊢
    have bnd:=one_free (Nat.mul_pos dp xp) cap (u:=y) (v:=b) (b:=b) yp blarge blarge small
    apply le_trans _ bnd
    apply le_mul_of_one_le_right _ (one b)
    unfold ratio unit
    positivity
  by_cases gu:16*D ≤ u
  · by_cases gv:16*D ≤ v
    · have b0 : ratio n d<2:=((le_mul_of_one_le_right rn (one u)).trans
        (le_mul_of_one_le_right (mul_nonneg rn (nn u)) (one v))).trans_lt below
      have bc:16*D ≤ b:=(Nat.mul_le_mul_left 16 (step.trans step2)).trans blarge
      exact (stop dp dc b0 (nn u) (nn v) (nn b) (unit_large Dp gu) (unit_large Dp gv)
        (unit_large Dp bc)).trans (margin_mono Dp (step.trans step2))
    · have sw:ratio n d*unit v*unit u<2:=by simpa only [mul_right_comm _ (unit u) (unit v)] using below
      simpa only [mul_right_comm _ (unit v) (unit u)] using peel v u vp up (by omega) sw
  · exact peel u v up vp (by omega) below

end FermatAdaptiveSeparation

/-!
 Dyadic tail of the ordinary reciprocal sum for two repeated odd primes.
We use @mfmiami's merged Erdos1052PathCount.polylog_bound at the strict
upper end of each shell. A geometric comparison sums the finite shells. -/
namespace FermatPolylogTail
open Finset EarlierPairArithmetic.FermatActualExterior

def charge (k : ℕ) : ℚ := ((k:ℚ)+2)^4/(2:ℚ)^k

private theorem decay {k : ℕ} (start : 32 ≤ k) : charge (k+1) ≤ (2/3)*charge k := by
  have kq : (32:ℚ) ≤ k := by exact_mod_cast start
  have ratio : (k:ℚ)+3 ≤ (17/16)*((k:ℚ)+2) := by linarith only [kq]
  have p4 := pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℚ)+3) ratio 4
  rw [mul_pow] at p4
  have bounded := p4.trans (mul_le_mul_of_nonneg_right (by norm_num : (17/16:ℚ)^4 ≤ 4/3)
    (by positivity : 0 ≤ ((k:ℚ)+2)^4))
  calc charge (k+1) = ((k:ℚ)+3)^4/((2:ℚ)^k*2) := by
         simp only [charge,Nat.cast_add,Nat.cast_one,pow_succ (2:ℚ),add_assoc]
         norm_num
       _ ≤ ((4/3)*((k:ℚ)+2)^4)/((2:ℚ)^k*2) := div_le_div_of_nonneg_right bounded (by positivity)
       _ = (2/3)*charge k := by unfold charge; ring

private theorem geometry (N m : ℕ) (start : 32 ≤ m) :
    (∑j∈range N,charge (m+j)) ≤ 3*charge m := by
  induction N generalizing m with
  | zero => simp [charge]; positivity
  | succ N ih =>
    rw [sum_range_succ']
    simp only [Nat.add_zero]
    have reindex : (∑j∈range N,charge (m+(j+1))) = ∑j∈range N,charge ((m+1)+j) := by
      exact sum_congr rfl (fun j _=>congrArg charge (by omega))
    rw [reindex]
    linarith only [ih (m+1) (by omega),decay start]

private theorem shell {n : ℕ} {S A : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (size : S.card=2)
    (k : ℕ) (sub : A⊆ordinary n S) (level : ∀p∈A,Nat.log 2 p=k) :
    ∑p∈A,1/(p:ℚ) ≤ charge k := by
  let Q := (n.primeFactors.erase 2).filter (fun p=>n.factorization p=1 ∧ p<2^(k+1))
  have incl : A⊆Q := by
    intro p mp
    have pm := sub mp
    obtain ⟨pp,p2⟩ := prime pm
    obtain ⟨pf,out⟩ := mem_filter.mp pm
    have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase pf))
    have no : ¬2 ≤ n.factorization p := fun h=>out ((spec p).mpr
      ⟨pp,p2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    have cap := Nat.lt_pow_succ_log_self (by decide : 1<2) p
    rw [level p mp] at cap
    exact mem_filter.mpr ⟨pf,by omega,cap⟩
  have count := Erdos1052PathCount.polylog_bound hn spec two (2^(k+1))
  change Q.card ≤ (Nat.log 2 (2^(k+1))+1)^(S.card+2) at count
  rw [size,Nat.log_pow (by decide : 1<2)] at count
  have ca : A.card ≤ (k+2)^4 := (card_le_card incl).trans count
  calc (∑p∈A,1/(p:ℚ)) ≤ ∑_p∈A,1/(2:ℚ)^k := by
         apply sum_le_sum
         intro p mp
         have bound := Nat.pow_log_le_self 2 (prime (sub mp)).1.ne_zero
         rw [level p mp] at bound
         exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast bound)
       _ = (A.card:ℚ)/(2:ℚ)^k := by simp [div_eq_mul_inv]
       _ ≤ charge k := div_le_div_of_nonneg_right (by exact_mod_cast ca) (by positivity)

/-- Valid for every subset of the ordinary support at or above 2^m. -/
theorem subset {n m : ℕ} {S T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (size : S.card=2)
    (start : 32 ≤ m) (sub : T⊆ordinary n S) (cut : ∀p∈T,2^m ≤ p) :
    (∑p∈T,1/(p:ℚ)) ≤ 3*((m:ℚ)+2)^4/(2:ℚ)^m := by
  let index := fun p:ℕ=>Nat.log 2 p-m
  let N := T.sup index+1
  have maps (p : ℕ) (mp : p∈T) : index p∈range N :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=index) mp))
  have pieces (j : ℕ) (_ : j∈range N) :
      (∑p∈T.filter (fun u=>index u=j),1/(p:ℚ)) ≤ charge (m+j) := by
    apply shell hn two spec size (m+j) ((filter_subset _ _).trans sub)
    intro p mp
    obtain ⟨mt,eq⟩ := mem_filter.mp mp
    have above := Nat.le_log_of_pow_le (by decide : 1<2) (cut p mt)
    change Nat.log 2 p-m=j at eq
    omega
  have combined := sum_le_sum pieces
  rw [sum_fiberwise_of_maps_to (g:=index) maps] at combined
  exact (combined.trans (geometry N m start)).trans_eq (by unfold charge; ring)

theorem ordinary_tail {n m : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (size : S.card=2)
    (start : 32 ≤ m) :
    (∑p∈(ordinary n S).filter (fun p=>2^m<p),1/(p:ℚ)) ≤ 3*((m:ℚ)+2)^4/(2:ℚ)^m :=
  subset hn two spec size start (filter_subset _ _) (fun _ mp=>(mem_filter.mp mp).2.le)

end FermatPolylogTail

/-! A quadratic cutoff for any reciprocal deficit of size 1/(4D).
No large numeral is evaluated: D enters only through its binary logarithm. -/
namespace FermatDyadicMargin
open Finset EarlierPairArithmetic.FermatActualExterior

private theorem growth (t : ℕ) : 3*(34+2*(t:ℚ))^4 < (2:ℚ)^(32+t) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    let x := 34+2*(t:ℚ)
    have pos : 0≤x := by dsimp [x]; positivity
    have base : x+2 ≤ 9/8*x := by
      dsimp [x]
      have h : 0≤(t:ℚ) := by positivity
      linarith only [h]
    have power := pow_le_pow_left₀ (by linarith : 0≤x+2) base 4
    rw [mul_pow] at power
    have le := power.trans (mul_le_mul_of_nonneg_right (by norm_num : (9/8:ℚ)^4 ≤ 2)
      (pow_nonneg pos 4))
    have numer : 34+2*((t+1:ℕ):ℚ)=x+2 := by push_cast; unfold x; ring
    rw [numer,Nat.add_succ,pow_succ (2:ℚ) (32+t)]
    change 3*x^4 < 2^(32+t) at ih
    linarith only [le,ih]

theorem scaled {n t : ℕ} {S T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (size : S.card=2)
    (sub : T⊆ordinary n S) (cut : ∀p∈T,2^(32+2*t) ≤ p) :
    (∑p∈T,1/(p:ℚ)) < 1/(2:ℚ)^t := by
  have upper := FermatPolylogTail.subset hn two spec size (m:=32+2*t) (by omega) sub cut
  apply upper.trans_lt
  have eq : (2:ℚ)^(32+2*t)=2^(32+t)*2^t := by rw [←pow_add]; congr 1; omega
  rw [eq,div_lt_div_iff₀ (by positivity) (by positivity)]
  have num := mul_lt_mul_of_pos_right (growth t) (by positivity : 0<(2:ℚ)^t)
  push_cast
  calc 3*(32+2*(t:ℚ)+2)^4*2^t = 3*(34+2*(t:ℚ))^4*2^t := by ring
       _ < (2:ℚ)^(32+t)*2^t := num
       _ = _ := by ring

def cutoff (D : ℕ) : ℕ := 2^(32+2*(Nat.log 2 D+3))

theorem cutoff_bound {D : ℕ} (dp : 0<D) : cutoff D ≤ 2^38*D^2 := by
  have wl := Nat.pow_log_le_self 2 dp.ne'
  calc cutoff D = 2^38*(2^(Nat.log 2 D))^2 := by
         unfold cutoff
         rw [←pow_mul,←pow_add]
         congr 1
         omega
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left wl 2)

theorem below {n D : ℕ} {S T : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (size : S.card=2) (dp : 0<D)
    (sub : T⊆ordinary n S) (cut : ∀p∈T,cutoff D ≤ p) :
    (∑p∈T,1/(p:ℚ)) < 1/(4*(D:ℚ)) := by
  have bound := scaled hn two spec size (t:=Nat.log 2 D+3) sub cut
  apply bound.trans_le
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<2) D
  have cast : (D:ℚ)<(2:ℚ)^(Nat.log 2 D+1) := by exact_mod_cast hi
  have eq : (2:ℚ)^(Nat.log 2 D+3)=2^(Nat.log 2 D+1)*4 := by ring
  apply one_div_le_one_div_of_le (by exact_mod_cast (show 0<4*D by omega))
  rw [eq]
  linarith only [cast]

end FermatDyadicMargin

/-! Recover a new ordinary prime from a deficit after the ten known primes,
three further ordinary primes, and the three exceptional components.
The dyadic tail uses @mfmiami's merged path-count theorem. -/
namespace FermatFourteenthActual
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatAdaptiveSeparation

def C (q r t : ℕ) := insert t (insert r (insert q core))
def num (q r t : ℕ) := 68719476736*(q+1)*(r+1)*(t+1)
def den (q r t : ℕ) := 34360432957*q*r*t

theorem prefix_ratio {q r t : ℕ} (qp : 0<q) (rp : 0<r) (tp : 0<t)
    (qo : q∉core) (ro : r∉insert q core) (to_ : t∉insert r (insert q core)) :
    (∏p∈C q r t,unit p) = ratio (num q r t) (den q r t) := by
  have fixed : (∏p∈core,unit p)=ratio 68719476736 34360432957 := by decide +kernel
  rw [C,prod_insert to_,prod_insert ro,prod_insert qo,fixed]
  calc _ = ratio 68719476736 34360432957*unit q*unit r*unit t := by ring
       _ = _ := by
         rw [join (by decide) qp,join (by positivity) rp,join (by positivity) tp]
         rfl

def oddPrefix (n y z q r t : ℕ) : ℚ :=
  ratio (num q r t) (den q r t)*unit (y^n.factorization y)*unit (z^n.factorization z)

theorem identity {n y z q r t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne : y≠z)
    (known : core⊆ordinary n {y,z}) (qm : q∈ordinary n {y,z}\core)
    (rm : r∈ordinary n {y,z}\insert q core) (tm : t∈ordinary n {y,z}\insert r (insert q core)) :
    oddPrefix n y z q r t*unit (2^n.factorization 2)*
      (∏p∈ordinary n {y,z}\C q r t,unit p)=2 := by
  let S:Finset ℕ:={y,z}
  let P:=ordinary n S
  have rq := (prime (mem_sdiff.mp qm).1).1.pos
  have rr := (prime (mem_sdiff.mp rm).1).1.pos
  have rt := (prime (mem_sdiff.mp tm).1).1.pos
  have pref := prefix_ratio rq rr rt (mem_sdiff.mp qm).2 (mem_sdiff.mp rm).2 (mem_sdiff.mp tm).2
  have sub : C q r t⊆P := insert_subset (mem_sdiff.mp tm).1
    (insert_subset (mem_sdiff.mp rm).1 (insert_subset (mem_sdiff.mp qm).1 known))
  have full := prod_sdiff (f:=unit) sub
  rw [pref] at full
  have yp := ((spec y).mp (by simp)).1
  have zp := ((spec z).mp (by simp)).1
  have yq : (0:ℚ)<y := by exact_mod_cast yp.pos
  have zq : (0:ℚ)<z := by exact_mod_cast zp.pos
  have rep : (shifted n S:ℚ)/(powers n S:ℚ)=unit (y^n.factorization y)*unit (z^n.factorization z) := by
    simp only [unit,S,shifted,powers,prod_pair ne,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    field_simp [yq.ne',zq.ne']; ring
  have rhs := FermatEleventhAbundance.ratio_formula hn two spec
  have eq : unit (2^n.factorization 2)*((shifted n S:ℚ)/(powers n S:ℚ))*(∏p∈P,unit p)=2 := by
    simpa only [unit,Nat.cast_pow,Nat.cast_ofNat] using rhs
  rw [rep,←full] at eq
  unfold oddPrefix
  convert eq using 1 <;> ring

theorem below {n y z q r t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne : y≠z)
    (known : core⊆ordinary n {y,z}) (qm : q∈ordinary n {y,z}\core)
    (rm : r∈ordinary n {y,z}\insert q core) (tm : t∈ordinary n {y,z}\insert r (insert q core)) :
    ratio (num q r t) (den q r t)*unit (y^n.factorization y)*unit (z^n.factorization z)<2 := by
  let X := ordinary n {y,z}\C q r t
  have eq := identity hn two spec ne known qm rm tm
  have yz : 0 < oddPrefix n y z q r t := by
    have qp := (prime (mem_sdiff.mp qm).1).1.pos
    have rp := (prime (mem_sdiff.mp rm).1).1.pos
    have tp := (prime (mem_sdiff.mp tm).1).1.pos
    unfold oddPrefix ratio num den unit
    positivity
  have binary : 1 < unit (2^n.factorization 2) := by
    unfold unit
    have pos : 0 < 1/((2^n.factorization 2:ℕ):ℚ) := by positivity
    linarith only [pos]
  have extra : 1 ≤ ∏p∈X,unit p := by
    apply one_le_prod
    intro p _
    unfold unit
    exact le_add_of_nonneg_right (by positivity)
  have strict := mul_lt_mul_of_pos_left binary yz
  rw [mul_one] at strict
  exact strict.trans_le ((le_mul_of_one_le_right (mul_nonneg yz.le (by linarith only [binary])) extra).trans eq.le)

theorem abundance {n y z q r t D : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne : y≠z)
    (known : core⊆ordinary n {y,z}) (qm : q∈ordinary n {y,z}\core)
    (rm : r∈ordinary n {y,z}\insert q core) (tm : t∈ordinary n {y,z}\insert r (insert q core))
    (marginBound : oddPrefix n y z q r t*unit (2^n.factorization 2) ≤ margin D) :
    1/(4*(D:ℚ)) ≤ ∑p∈ordinary n {y,z}\C q r t,1/(p:ℚ) := by
  let X:=ordinary n {y,z}\C q r t
  let f:=fun p:ℕ => 1/(p:ℚ)
  let A:=oddPrefix n y z q r t*unit (2^n.factorization 2)
  have eq := identity hn two spec ne known qm rm tm
  change A*(∏p∈X,(1+f p))=2 at eq
  have xb := FermatEleventhAbundance.tail_product f X (fun p=>by dsimp [f]; positivity)
  have av : 0 ≤ A := by dsimp [A,oddPrefix,unit,ratio]; positivity
  have raw := mul_le_mul_of_nonneg_left xb av
  rw [←mul_assoc,eq,mul_one] at raw
  change A ≤ 2*(1-1/(4*(D:ℚ))) at marginBound
  change 1/(4*(D:ℚ)) ≤ ∑p∈X,f p
  linarith only [raw,marginBound]

theorem next_prime {n y z q r t D m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne : y≠z)
    (known : core⊆ordinary n {y,z}) (qm : q∈ordinary n {y,z}\core)
    (rm : r∈ordinary n {y,z}\insert q core) (tm : t∈ordinary n {y,z}\insert r (insert q core))
    (marginBound : oddPrefix n y z q r t*unit (2^n.factorization 2) ≤ margin D)
    (start : 32 ≤ m) (small : 3*((m:ℚ)+2)^4/(2:ℚ)^m < 1/(4*(D:ℚ))) :
    ∃s∈ordinary n {y,z}\C q r t,s ≤ 2^m ∧ ∀v∈ordinary n {y,z}\C q r t,s ≤ v := by
  let X := ordinary n {y,z}\C q r t
  have lower := abundance hn two spec ne known qm rm tm marginBound
  have hit : ∃s∈X,s ≤ 2^m := by
    by_contra! missing
    have upper := FermatPolylogTail.subset hn two spec (card_pair ne) start
      (show X⊆ordinary n {y,z} from sdiff_subset) (fun p hp=>(missing p hp).le)
    exact (not_lt_of_ge lower) (upper.trans_lt small)
  obtain ⟨v,mv,b⟩ := hit
  have ex : X.Nonempty := ⟨v,mv⟩
  exact ⟨X.min' ex,min'_mem _ _,(min'_le X v mv).trans b,fun p mp=>min'_le _ _ mp⟩

end FermatFourteenthActual

/-! Fixed denominator caps and exact shell comparisons for the two
ten-prime branches. Here the lower binary exponent 1616 suffices in both. -/
namespace FermatFourteenthNumbers
open FermatAdaptiveSeparation

def lowD : ℕ := 34360432957*177481*2500000*26100000000
def highD : ℕ := 34360432957*155383*40000000*26100000000
def lowBound := level lowD
def highBound := level (level highD)
def cap (z:ℕ) : ℕ := if z=65537 then 2^257 else 2^500

theorem low {N d u v b:ℕ} (dp:0<d) (dc:d ≤ lowD) (up:0<u)
    (vp:65537^16 ≤ v) (bp:2^1616 ≤ b) (below:ratio N d*unit u*unit v<2) :
    ratio N d*unit u*unit v*unit b ≤ margin lowBound := by
  have rn:0 ≤ ratio N d*unit u:=by unfold ratio unit; positivity
  have vn:1 ≤ unit v:=by unfold unit; exact le_add_of_nonneg_right (by positivity)
  have pre:ratio N d*unit u<2:=(le_mul_of_one_le_right rn vn).trans_lt below
  exact one_free dp dc up ((by decide +kernel : 16*level lowD ≤ 65537^16).trans vp)
    ((by decide +kernel : 16*level lowD ≤ 2^1616).trans bp) pre

theorem high {N d u v b:ℕ} (dp:0<d) (dc:d ≤ highD) (up:0<u) (vp:0<v)
    (bp:2^1616 ≤ b) (below:ratio N d*unit u*unit v<2) :
    ratio N d*unit u*unit v*unit b ≤ margin highBound := by
  exact two_free dp dc up vp ((by decide +kernel : 16*level (level highD) ≤ 2^1616).trans bp) below

theorem low_test : 3*((257:ℚ)+2)^4/(2:ℚ)^257 < 1/(4*(lowBound:ℚ)) := by decide +kernel
theorem high_test : 3*((500:ℚ)+2)^4/(2:ℚ)^500 < 1/(4*(highBound:ℚ)) := by decide +kernel

end FermatFourteenthNumbers

/-! Explicit bounds for the fourteenth ordinary prime in the two binary-index branches. -/
namespace FermatFourteenthWindow
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatAdaptiveSeparation FermatFourteenthActual
open FermatFourteenthNumbers

theorem first_four {n y z:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne:y≠z) (yl:25000 ≤ y) (yh:y ≤ FermatBaseInterval.maximumY)
    (branch:(z=65537 ∧ 40423 ≤ y ∧ 16 ≤ n.factorization z) ∨ (167772161 ≤ z ∧ z%3=2))
    (ab:1616 ≤ n.factorization 2) (known:core⊆ordinary n {y,z}) :
    ∃q∈ordinary n {y,z}\core,∃r∈ordinary n {y,z}\insert q core,
      ∃t∈ordinary n {y,z}\insert r (insert q core),∃s∈ordinary n {y,z}\C q r t,
      q<r ∧ r<t ∧ t<s ∧ q<FermatEleventhActual.cutoff z ∧ r ≤ FermatTwelfthActual.limit z ∧
      t ≤ 26100000000 ∧ s ≤ cap z ∧ (∀v∈ordinary n {y,z}\core,q ≤ v) ∧
      (∀v∈ordinary n {y,z}\insert q core,r ≤ v) ∧
      (∀v∈ordinary n {y,z}\insert r (insert q core),t ≤ v) ∧ (∀v∈ordinary n {y,z}\C q r t,s ≤ v) := by
  obtain ⟨q,qm,r,rm,t,tm,qr,rt,qc,rc,tc,qmin,rmin,tmin⟩:=
    FermatThirteenthComplete.first_three hn two spec ne yl yh (branch.imp (fun h=>⟨h.1,h.2.1⟩) id)
      (by omega) known
  have below:=FermatFourteenthActual.below hn two spec ne known qm rm tm
  have qp:=(prime (mem_sdiff.mp qm).1).1.pos
  have rp:=(prime (mem_sdiff.mp rm).1).1.pos
  have tp:=(prime (mem_sdiff.mp tm).1).1.pos
  have dp:0<den q r t:=by unfold den; positivity
  have up:0<y^n.factorization y:=pow_pos (by omega) _
  have vp:0<z^n.factorization z:=pow_pos ((spec z).mp (by simp)).1.pos _
  have bp:=Nat.pow_le_pow_right (by decide : 0<2) ab
  have hit:∃s∈ordinary n {y,z}\C q r t,s ≤ cap z ∧ ∀v∈ordinary n {y,z}\C q r t,s ≤ v := by
    rcases branch with ⟨eq,ylo,ze⟩|⟨zlo,zr⟩
    · subst z
      change q<177482 at qc
      change r ≤ 2500000 at rc
      have dc:den q r t ≤ lowD:=by unfold den lowD; gcongr <;> omega
      have mb:=FermatFourteenthNumbers.low dp dc up (Nat.pow_le_pow_right (by decide : 0<65537) ze) bp below
      exact next_prime hn two spec ne known qm rm tm mb (by decide : 32 ≤ 257) low_test
    · have nz:z≠65537:=by omega
      simp only [FermatEleventhActual.cutoff,nz,if_false] at qc
      simp only [FermatTwelfthActual.limit,nz,if_false] at rc
      have dc:den q r t ≤ highD:=by unfold den highD; gcongr <;> omega
      have mb:=FermatFourteenthNumbers.high dp dc up vp bp below
      simpa only [cap,nz,if_false] using next_prime hn two spec ne known qm rm tm mb (by decide : 32 ≤ 500) high_test
  obtain ⟨s,sm,sc,smin⟩:=hit
  have sx:s∈ordinary n {y,z}\insert r (insert q core):=mem_sdiff.mpr
    ⟨(mem_sdiff.mp sm).1,fun h=>(mem_sdiff.mp sm).2 (mem_insert_of_mem h)⟩
  have diff:s≠t:=by rintro rfl; exact (mem_sdiff.mp sm).2 (mem_insert_self s _)
  have le:=tmin s sx
  exact ⟨q,qm,r,rm,t,tm,s,sm,qr,rt,by omega,qc,rc,tc,sc,qmin,rmin,tmin,smin⟩

end FermatFourteenthWindow
