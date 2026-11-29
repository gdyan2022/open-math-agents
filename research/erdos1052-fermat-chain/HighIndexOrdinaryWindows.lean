import FourteenthOrdinaryBounds
import OrdinaryValuationRemainder

/-! Extend any finite collection of ordinary primes when the binary exponent
is large relative to their product. -/
namespace FermatFinitePrefix
open Finset EarlierPairArithmetic.FermatActualExterior FermatAdaptiveSeparation

def num (U:Finset ℕ):ℕ:=∏p∈U,(p+1)
def den (U:Finset ℕ):ℕ:=∏p∈U,p
def oddPrefix (n y z:ℕ) (U:Finset ℕ):ℚ:=ratio (num U) (den U)*unit (y^n.factorization y)*unit (z^n.factorization z)

theorem prefix_ratio (U:Finset ℕ) (pos:∀p∈U,0<p) : ∏p∈U,unit p=ratio (num U) (den U) := by
  induction U using Finset.induction_on with
  | empty => norm_num [num,den,ratio]
  | insert p U absent ih =>
    have pp:=pos p (mem_insert_self p U)
    have pu (u:ℕ) (mu:u∈U):0<u:=pos u (mem_insert_of_mem mu)
    have dp:0<den U:=prod_pos pu
    rw [prod_insert absent,ih pu,mul_comm (unit p),join dp pp]
    simp only [num,den,prod_insert absent,Nat.mul_comm (p+1),Nat.mul_comm p]

theorem identity {n y z:ℕ} {U:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne:y≠z)
    (sub:U⊆ordinary n {y,z}) :
    oddPrefix n y z U*unit (2^n.factorization 2)*(∏p∈ordinary n {y,z}\U,unit p)=2 := by
  let S:Finset ℕ:={y,z}
  let P:=ordinary n S
  have pref:=prefix_ratio U (fun p hp=>(prime (sub hp)).1.pos)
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

theorem below {n y z:ℕ} {U:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne:y≠z)
    (sub:U⊆ordinary n {y,z}) :
    oddPrefix n y z U<2 := by
  let X:=ordinary n {y,z}\U
  have eq:=identity hn two spec ne sub
  have yz:0<oddPrefix n y z U:=by
    have dp:0<den U:=prod_pos (fun p hp=>(prime (sub hp)).1.pos)
    have np:0<num U:=prod_pos (fun p _=>Nat.succ_pos p)
    unfold oddPrefix ratio unit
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

theorem next {n y z d m:ℕ} {U:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne:y≠z)
    (sub:U⊆ordinary n {y,z}) (size:den U ≤ 2^d)
    (large:16*level (level (2^d)) ≤ 2^n.factorization 2) (start:32 ≤ m)
    (small:3*((m:ℚ)+2)^4/(2:ℚ)^m < 1/(4*((level (level (2^d))):ℚ))) :
    ∃v∈ordinary n {y,z}\U,v ≤ 2^m := by
  let X:=ordinary n {y,z}\U
  let E:=level (level (2^d))
  have dp:0<den U:=prod_pos (fun p hp=>(prime (sub hp)).1.pos)
  have yp:=((spec y).mp (by simp)).1.pos
  have zp:=((spec z).mp (by simp)).1.pos
  have h:=below hn two spec ne sub
  have marginBound:oddPrefix n y z U*unit (2^n.factorization 2) ≤ margin E :=
    two_free dp size (pow_pos yp _) (pow_pos zp _) large h
  have eq:=identity hn two spec ne sub
  let f:=fun p:ℕ=>1/(p:ℚ)
  let A:=oddPrefix n y z U*unit (2^n.factorization 2)
  change A*(∏p∈X,(1+f p))=2 at eq
  have av:0 ≤ A:=by dsimp [A,oddPrefix,unit,ratio]; positivity
  have raw:=mul_le_mul_of_nonneg_left (FermatEleventhAbundance.tail_product f X (fun p=>by dsimp [f]; positivity)) av
  rw [←mul_assoc,eq,mul_one] at raw
  change A ≤ 2*(1-1/(4*(E:ℚ))) at marginBound
  have lower:1/(4*(E:ℚ)) ≤ ∑p∈X,f p:=by linarith only [raw,marginBound]
  by_contra! miss
  have upper:=FermatPolylogTail.subset hn two spec (card_pair ne) start
    (show X⊆ordinary n {y,z} from sdiff_subset) (fun p hp=>(miss p hp).le)
  exact (not_lt_of_ge lower) (upper.trans_lt small)

theorem enlarge {n y z k d m:ℕ} {U:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne:y≠z)
    (sub:U⊆ordinary n {y,z}) (count:k ≤ U.card) (size:den U ≤ 2^d)
    (large:16*level (level (2^d)) ≤ 2^n.factorization 2) (start:32 ≤ m)
    (small:3*((m:ℚ)+2)^4/(2:ℚ)^m < 1/(4*((level (level (2^d))):ℚ))) :
    ∃V⊆ordinary n {y,z}, k+1 ≤ V.card ∧ den V ≤ 2^(d+m) := by
  obtain ⟨v,hv,b⟩:=next hn two spec ne sub size large start small
  obtain ⟨inside,absent⟩:=mem_sdiff.mp hv
  refine ⟨insert v U,insert_subset inside sub,by simpa [absent] using Nat.succ_le_succ count,?_⟩
  simp only [den,prod_insert absent,pow_add]
  simpa only [den,Nat.mul_comm v,Nat.mul_comm (2^m)] using Nat.mul_le_mul b size

end FermatFinitePrefix

/-! Uniform exponent arithmetic for extending a bounded ordinary-prime set. -/
namespace FermatFiniteIteration
open Finset EarlierPairArithmetic.FermatActualExterior FermatAdaptiveSeparation FermatFinitePrefix

theorem square_levels (d:ℕ) : level (level (2^d))=2^(4*d+12) := by
  unfold level
  rw [show (16:ℕ)=2^4 by decide]
  simp only [←pow_add]
  congr 1 <;> omega

theorem binary_room {a d:ℕ} (h:4*d+16 ≤ a) : 16*level (level (2^d)) ≤ 2^a := by
  rw [square_levels,show (16:ℕ)=2^4 by decide,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem shell_test (d:ℕ) (small:4*d+130 ≤ 2^20) :
    3*((((4*d+128:ℕ):ℚ)+2)^4)/(2:ℚ)^(4*d+128) < 1/(4*((level (level (2^d))):ℚ)) := by
  rw [square_levels]
  push_cast
  have cap : 4*(d:ℚ)+128+2 ≤ 2^20 := by exact_mod_cast (show 4*d+128+2 ≤ 2^20 by omega)
  have bound : 3*(4*(d:ℚ)+128+2)^4 < (2:ℚ)^114 := by
    calc _ ≤ 3*((2:ℚ)^20)^4 := by gcongr
         _ < _ := by norm_num
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  calc _ < (2:ℚ)^114*(4*2^(4*d+12)) := mul_lt_mul_of_pos_right bound (by positivity)
       _ = _ := by
        rw [show (4:ℚ)=2^2 by norm_num,←pow_add,←pow_add]
        congr 1 <;> omega

theorem step {n y z k d:ℕ} {U:Finset ℕ}
    (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne:y≠z)
    (sub:U⊆ordinary n {y,z}) (count:k ≤ U.card) (size:den U ≤ 2^d)
    (room:4*d+16 ≤ n.factorization 2) (small:4*d+130 ≤ 2^20) :
    ∃V⊆ordinary n {y,z}, k+1 ≤ V.card ∧ den V ≤ 2^(5*d+128) := by
  have eq:5*d+128=d+(4*d+128):=by omega
  rw [eq]
  exact enlarge hn two spec ne sub count size (binary_room room) (by omega) (shell_test d small)

end FermatFiniteIteration

/-! A bounded partial ordinary product cannot exhaust the ordinary support
if its binary weight is too small. Parity then forces two more primes. -/
namespace FermatTwentyOrdinary
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior

theorem bounded_weight {U X : Finset ℕ} {b : ℕ} (sub : X⊆U) (large : ∀p∈U,2 ≤ p)
    (cap : (∏p∈U,p) ≤ 2^b) : (∑p∈X,(p+1).factorization 2) ≤ 2*b := by
  have point (p : ℕ) (mp : p∈X) : 2^(p+1).factorization 2 ≤ p^2 := by
    have h := Nat.le_of_dvd (Nat.succ_pos p) (Nat.ordProj_dvd (p+1) 2)
    change 2^(p+1).factorization 2 ≤ p+1 at h
    have hp := large p (sub mp)
    have twice := Nat.mul_le_mul_right p hp
    rw [←pow_two] at twice
    omega
  have bound : 2^(∑p∈X,(p+1).factorization 2) ≤ 2^(2*b) := by
    calc 2^(∑p∈X,(p+1).factorization 2) = ∏p∈X,2^(p+1).factorization 2 := by rw [prod_pow_eq_pow_sum]
         _ ≤ ∏p∈X,p^2 := prod_le_prod (fun _ _=>Nat.zero_le _) point
         _ ≤ ∏p∈U,p^2 := prod_le_prod_of_subset_of_one_le sub (fun _ _=>Nat.zero_le _)
           (fun p mp _=>by have := large p mp; exact Nat.one_le_pow _ _ (by omega))
         _ = (∏p∈U,p)^2 := by rw [prod_pow]
         _ ≤ (2^b)^2 := Nat.pow_le_pow_left cap 2
         _ = 2^(2*b) := by rw [←pow_mul,Nat.mul_comm b 2]
  by_contra! too
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1<2) too)) bound

theorem extend {n y z b k : ℕ} {U : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne : y≠z) (yl : 3<y) (zl : 3<z)
    (ey : Even (n.factorization y)) (ez : Even (n.factorization z))
    (known : core⊆ordinary n {y,z}) (sub : U⊆ordinary n {y,z}) (size : 2*k ≤ U.card)
    (cap : (∏p∈U,p) ≤ 2^b) (weight : 37+2*b < n.factorization 2) :
    2*k+2 ≤ (ordinary n {y,z}).card := by
  let P := ordinary n {y,z}
  have proper : U≠P := by
    intro eq
    have all : (∏p∈P,p) ≤ 2^b := eq ▸ cap
    have max := bounded_weight (show P\core⊆P from sdiff_subset) (fun p mp=>(prime mp).1.two_le) all
    have actual := FermatFourOutside.mass hn two ne spec ey ez known
    change n.factorization 2=37+∑p∈P\core,(p+1).factorization 2 at actual
    omega
  have lt : U.card<P.card := by
    by_contra! h
    exact proper (eq_of_subset_of_card_le sub h)
  obtain ⟨a,ev⟩ := FermatOutsideParity.even_card hn two spec ne yl zl known
  have total := card_sdiff_add_card_eq_card known
  have ten : core.card=10 := by decide +kernel
  change (P\core).card=a+a at ev
  change (P\core).card+core.card=P.card at total
  change 2*k+2 ≤ P.card
  omega

theorem twenty {n y z : ℕ} {U : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (spec : ∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne : y≠z) (yl : 3<y) (zl : 3<z)
    (ey : Even (n.factorization y)) (ez : Even (n.factorization z))
    (known : core⊆ordinary n {y,z}) (sub : U⊆ordinary n {y,z}) (size : 18 ≤ U.card)
    (cap : (∏p∈U,p) ≤ 2^432468) (ab : 2^20 ≤ n.factorization 2) :
    20 ≤ (ordinary n {y,z}).card := by
  exact extend hn two spec ne yl zl ey ez known sub (k:=9) size cap
    ((by decide : 37+2*432468<2^20).trans_le ab)

end FermatTwentyOrdinary

/-! Four further applications of denominator separation in the high-index
branch. The ordinary count closes by two-adic mass and parity. -/
namespace FermatHighTwenty
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior FermatFinitePrefix

theorem seed {n y z:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne:y≠z)
    (yl:25000 ≤ y) (yh:y ≤ FermatBaseInterval.maximumY)
    (zl:167772161 ≤ z) (zr:z%3=2) (ab:1616 ≤ n.factorization 2)
    (known:core⊆ordinary n {y,z}) :
    ∃U⊆ordinary n {y,z},14 ≤ U.card ∧ den U ≤ 2^660 := by
  obtain ⟨q,qm,r,rm,t,tm,s,sm,qr,rt,ts,qc,rc,tc,sc,_⟩:=
    FermatFourteenthWindow.first_four hn two spec ne yl yh (Or.inr ⟨zl,zr⟩) ab known
  have qo:=(mem_sdiff.mp qm).2
  have ro:=(mem_sdiff.mp rm).2
  have zout:z≠65537:=by omega
  have tout:=(mem_sdiff.mp tm).2
  have sout: s∉insert t (insert r (insert q core)) :=(mem_sdiff.mp sm).2
  let U:=insert s (insert t (insert r (insert q core)))
  have sub:U⊆ordinary n {y,z}:=insert_subset (mem_sdiff.mp sm).1 (insert_subset (mem_sdiff.mp tm).1
    (insert_subset (mem_sdiff.mp rm).1 (insert_subset (mem_sdiff.mp qm).1 known)))
  have k:core.card=10:=by decide +kernel
  have card:U.card=14:=by simp [U,card_insert_of_notMem,sout,tout,ro,qo,k]
  have cprod:(∏p∈core,p) ≤ 2^73:=by decide +kernel
  have qbound:q ≤ 2^18:=by simp [FermatEleventhActual.cutoff,zout] at qc; omega
  have rbound:r ≤ 2^26:=by simp [FermatTwelfthActual.limit,zout] at rc; omega
  have tbound:t ≤ 2^35:=tc.trans (by decide)
  have sbound:s ≤ 2^500:=by simpa only [FermatFourteenthNumbers.cap,zout,if_false] using sc
  refine ⟨U,sub,card.ge,?_⟩
  unfold den U
  rw [prod_insert sout,prod_insert tout,prod_insert ro,prod_insert qo]
  calc _ ≤ (2:ℕ)^500*(2^35*(2^26*(2^18*2^73))) := Nat.mul_le_mul sbound
             (Nat.mul_le_mul tbound (Nat.mul_le_mul rbound (Nat.mul_le_mul qbound cprod)))
       _ ≤ 2^660 := by decide +kernel

theorem high {n y z:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (ne:y≠z)
    (yl:25000 ≤ y) (yh:y ≤ FermatBaseInterval.maximumY) (zl:167772161 ≤ z) (zr:z%3=2)
    (ey:Even (n.factorization y)) (ez:Even (n.factorization z)) (ab:2^20 ≤ n.factorization 2)
    (known:core⊆ordinary n {y,z}) : 20 ≤ (ordinary n {y,z}).card := by
  have power:1048576 ≤ n.factorization 2:=ab
  obtain ⟨U,sub,card,size⟩:=seed hn two spec ne yl yh zl zr (by omega) known
  obtain ⟨V,sv,cv,wv⟩:=FermatFiniteIteration.step hn two spec ne sub card size (by omega) (by decide)
  change 15 ≤ V.card at cv
  change den V ≤ 2^3428 at wv
  obtain ⟨W,sw,cw,ww⟩:=FermatFiniteIteration.step hn two spec ne sv cv wv (by omega) (by decide)
  change 16 ≤ W.card at cw
  change den W ≤ 2^17268 at ww
  obtain ⟨X,sx,cx,wx⟩:=FermatFiniteIteration.step hn two spec ne sw cw ww (by omega) (by decide)
  change 17 ≤ X.card at cx
  change den X ≤ 2^86468 at wx
  obtain ⟨Y,sy,cy,wy⟩:=FermatFiniteIteration.step hn two spec ne sx cx wx (by omega) (by decide)
  exact FermatTwentyOrdinary.twenty hn two spec ne (by omega) (by omega) ey ez known sy cy wy ab

end FermatHighTwenty
