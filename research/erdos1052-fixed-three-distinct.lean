import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1
import Mathlib

/-! A finite prime forest for the completely additive occurrence weights. -/
namespace FixedThreeForest

structure Rules (W : ℕ → ℕ → ℕ) : Prop where
  mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x*y) = W b x + W b y
  two : ∀ b, W b 2 = if b=2 then 1 else 0
  three : ∀ b, W b 3 = if b=3 then 1 else 0
  shift : ∀ b p, p.Prime → 5≤p → W b p = W b (p+1) + if b=p then 1 else 0

private def grade (x : ℕ) := if x.Prime then 2*x-1 else x

/-- The list records every prime at least five in the expansion, with multiplicity. -/
theorem occurrence_list {W : ℕ → ℕ → ℕ} (h : Rules W) (n : ℕ) (hn : 0<n) :
    ∃ L : List ℕ, (∀ p ∈ L, p.Prime ∧ 5≤p) ∧
      (∀ p, p.Prime → 5≤p → L.count p = W p n) ∧
      n*(L.map (·+1)).prod = 2^(W 2 n)*3^(W 3 n)*L.prod := by
  induction n using (measure grade).wf.induction with
  | h n ih =>
    have unit (b : ℕ) : W b 1=0 := by have H:=h.mult b 1 1 (by decide) (by decide); simp at H; omega
    by_cases heq : n=1
    · subst n; exact ⟨[],by simp,by simp [unit],by simp [unit]⟩
    by_cases htwo : n=2
    · subst n
      refine ⟨[],by simp,?_,by simp [h.two]⟩
      intro p _ hp
      simp [h.two,show p≠2 by omega]
    by_cases hthree : n=3
    · subst n
      refine ⟨[],by simp,?_,by simp [h.three]⟩
      intro p _ hp
      simp [h.three,show p≠3 by omega]
    by_cases hp : n.Prime
    · have big : 5≤n := by have h4 : n ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp); omega
      have odd := hp.odd_of_ne_two htwo
      have notp : ¬(n+1).Prime := by
        apply Nat.not_prime_of_dvd_of_lt (show 2∣n+1 by obtain ⟨r,hr⟩:=odd; omega) (by decide) (by omega)
      have small : grade (n+1)<grade n := by simp only [grade,notp,hp,if_false,if_true]; omega
      obtain ⟨L,pr,cnt,bal⟩ := ih (n+1) small (by omega)
      refine ⟨n::L,?_,?_,?_⟩
      · simpa [hp,big] using pr
      · intro p pp pb
        rw [h.shift p n hp big,List.count_cons,cnt p pp pb]
        by_cases eq : p=n
        · subst p; simp
        · simp [eq,Ne.symm eq]
      · simp only [List.map_cons,List.prod_cons,h.shift 2 n hp big,h.shift 3 n hp big,
          show (2:ℕ)≠n by omega,show (3:ℕ)≠n by omega,if_false,add_zero]
        linear_combination n*bal
    · obtain ⟨a,b,han,hbn,hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hp
      have ha : 2≤a := by by_contra! H; interval_cases a <;> simp_all
      have hb : 2≤b := by by_contra! H; interval_cases b <;> simp_all
      have ga : grade a<grade n := by
        have bound := Nat.mul_le_mul_left a hb
        unfold grade; rw [if_neg hp]; split <;> omega
      have gb : grade b<grade n := by
        have bound := Nat.mul_le_mul_right b ha
        unfold grade; rw [if_neg hp]; split <;> omega
      obtain ⟨A,apr,ac,ab⟩ := ih a ga (by omega)
      obtain ⟨B,bpr,bc,bb⟩ := ih b gb (by omega)
      subst n
      refine ⟨A++B,?_,?_,?_⟩
      · intro p hp
        exact (List.mem_append.mp hp).elim (apr p) (bpr p)
      · intro p pp pb
        rw [List.count_append,ac p pp pb,bc p pp pb,h.mult p a b (by omega) (by omega)]
      · simp only [List.map_append,List.prod_append,h.mult _ a b (by omega) (by omega),pow_add]
        calc
          _ = (a*(A.map (·+1)).prod)*(b*(B.map (·+1)).prod) := by ring
          _ = _ := by rw [ab,bb]; ring

end FixedThreeForest

namespace FixedThreeForest

def mass (W : ℕ → ℕ → ℕ) (n : ℕ) := 2^(W 2 n)*3^(W 3 n)

theorem mass_ge {W} (h : Rules W) {n : ℕ} (hn : 0 < n) : n ≤ mass W n := by
  obtain ⟨L,hL,_,bal⟩ := occurrence_list h n hn
  have pos : 0 < L.prod := List.prod_pos (fun p hp => (hL p hp).1.pos)
  have shift (T : List ℕ) : T.prod ≤ (T.map (·+1)).prod := by
    induction T with
    | nil => simp
    | cons p tail ih => simpa using Nat.mul_le_mul (Nat.le_succ p) ih
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left n (shift L)).trans_eq bal) pos

theorem mass_mul {W} (h : Rules W) {m n : ℕ} (hm : m≠0) (hn : n≠0) :
    mass W (m*n)=mass W m*mass W n := by
  simp only [mass,h.mult _ _ _ hm hn,pow_add]; ring

theorem weight_mono {W} (h : Rules W) {m n : ℕ} (b : ℕ) (hn : n≠0) (hd : m ∣ n) : W b m ≤ W b n := by
  obtain ⟨r,rfl⟩:=hd
  have hm : m≠0 := fun v => hn (by simp [v])
  have hr : r≠0 := fun v => hn (by simp [v])
  rw [h.mult b _ _ hm hr]; omega

theorem local_deficiency {W} (h : Rules W) {m n : ℕ} (hn : n≠0) (hd : m ∣ n)
    (below : mass W n < 2*n) : mass W m < 2*m := by
  obtain ⟨r,rfl⟩:=hd
  have hm : m≠0 := fun v => hn (by simp [v])
  have hr : r≠0 := fun v => hn (by simp [v])
  rw [mass_mul h hm hr] at below
  exact Nat.lt_of_mul_lt_mul_right ((Nat.mul_le_mul_left (mass W m) (mass_ge h hr.bot_lt)).trans_lt
    (by simpa only [Nat.mul_assoc] using below))

end FixedThreeForest

/- The analytic tail and endpoint argument use drdedge's SevenFrontier and
  SevenComponents, PR #47497. The occurrence list and mass bounds above are
  from the companion multiplicity proof. Keeping the exceptional endpoint
  yields both its primality and its occurrence in every flat layer. -/
namespace MersenneLayer
open Finset SevenFrontier SevenComponents
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem necessary_endpoint {T G Y : ℕ} {P : Finset ℕ}
    (large : 3≤T)
    (big : 2^T≤Y) (factor : (2^T+1)*G=2^T*Y+1)
    (pr : ∀q∈P,q.Prime ∧ 3<q) (power : ∃v : ℕ, Y=2^v)
    (balance : G*(∏q∈P,(q+1))=Y*(∏q∈P,q)) : 2^(T+1)-1 ∈ P := by
  by_contra missing
  let Z : ℕ := 2^T
  change (Z+1)*G=Z*Y+1 at factor
  change Z≤Y at big
  have z4 : 4≤Z := (by decide : 4≤2^3).trans (Nat.pow_le_pow_right (by decide) large)
  have yp : 0<Y := by omega
  have gy : G≤Y := by nlinarith only [factor,big,z4]
  have zy : Z*(Y-G)<G := by
    have diff : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [factor,congrArg (Z*·) diff]
  have floorP (q) (hq:q∈P) : Z<q := by
    have product : 0<∏p∈P.erase q,p := prod_pos (fun p hp=>(pr p (mem_of_mem_erase hp)).1.pos)
    have inc : (∏p∈P.erase q,p)≤∏p∈P.erase q,(p+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
    have eq:=balance
    rw [←mul_prod_erase P (fun p=>p+1) hq,←mul_prod_erase P (fun p=>p) hq] at eq
    have qineq : (G*(q+1))*(∏p∈P.erase q,p)≤(Y*q)*(∏p∈P.erase q,p) := by
      have step:=Nat.mul_le_mul_left (G*(q+1)) inc
      simpa only [mul_assoc] using step.trans_eq (by simpa only [mul_assoc] using eq)
    have qb:=Nat.le_of_mul_le_mul_right qineq product
    by_contra! no
    have d : Y-G+G=Y := Nat.sub_add_cancel gy
    nlinarith only [zy,qb,congrArg (·*q) d,Nat.mul_le_mul_right (Y-G) no]
  have pp (q) (hq:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q hq).1,by have := (pr q hq).2; omega⟩
  have only2 (q : ℕ) (pq:q.Prime) (d:q∣Y) : q∈({2}:Finset ℕ) := by
    obtain ⟨v,hv⟩:=power
    rw [hv] at d
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d))
  have twice : (2^0+1)*G*(∏p∈P,(p+1))=2^(0+1)*Y*(∏p∈P,p) := by
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) balance
  let W:=fun q:ℕ=>((q:ℚ)+1)/((q:ℚ)-1)
  obtain ⟨L,sub,leaf,low⟩:=master_gen (m:=0) pp only2 yp twice W
    (fun q h=>⟨one_add_le_B (pr q h).1.two_le,le_rfl⟩) (fun _ _ _ _ _ _ bad=>(bad rfl).elim)
  have allM (q) (hq:q∈L) : ∃k:ℕ,T+2≤k ∧ k%2=1 ∧ q+1=2^k := by
    have fac (p : ℕ) (hp:p.Prime) (d:p∣q+1) : p=2 := by
      by_contra no
      exact no (mem_singleton.mp (leaf q hq p hp no d))
    let k := (q+1).primeFactorsList.length
    have eq : q+1=2^k := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q) (fun hp hd=>fac _ hp hd)
    have qprime := (pr q (sub hq)).1
    have qbig := (pr q (sub hq)).2
    have pk := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by intro e; rw [e] at eq; norm_num at eq; omega) (by convert qprime using 1; omega)).2
    have kodd := pk.mod_two_eq_one_iff_ne_two.mpr (by intro e; rw [e] at eq; norm_num at eq; omega)
    have kt : T<k := by
      by_contra! no
      have le := Nat.pow_le_pow_right (by decide : 0<2) no
      have lt := floorP q (sub hq)
      change 2^T<q at lt; omega
    have ne : k≠T+1 := by
      intro ek
      rw [ek] at eq
      have eq' : 2^(T+1)-1=q := by omega
      exact missing (eq'.symm ▸ sub hq)
    exact ⟨k,by omega,kodd,eq⟩
  have tail := mersenne_excess_sum (by omega : 2≤T+2) allM
  have wt (q) (hq:q∈L) : 1≤W q := by
    have := one_add_le_B (pr q (sub hq)).1.two_le
    dsimp [W]; linarith [show 0≤1/(q:ℚ) by positivity]
  have rhs : 1≤((G:ℚ)/Y)*(∏q∈L,W q) := by norm_num at low; linarith only [low]
  have gap:=gap_of_prod wt (show (0:ℚ)≤(G:ℚ)/Y by positivity) rhs
  have mass : (∑q∈L,(W q-1))=∑q∈L,2/((q:ℚ)-1) := by
    apply sum_congr rfl; intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (sub hq)).2
    dsimp [W]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [mass] at gap
  have zp : (0:ℚ)<Z := by exact_mod_cast (show 0<Z by omega)
  have lower : (4:ℚ)≤Z := by exact_mod_cast z4
  have yy : (0:ℚ)<Y := by exact_mod_cast yp
  have yz : (Z:ℚ)≤Y := by exact_mod_cast big
  have eqQ : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have z8 : (8:ℚ)≤Z := by exact_mod_cast ((by decide : 8≤(2:ℕ)^3).trans (Nat.pow_le_pow_right (by decide) large))
  have identity : 1-(G:ℚ)/Y=(Y-1)/(((Z:ℚ)+1)*Y) := by
    field_simp [ne_of_gt yy,show (Z:ℚ)+1≠0 by linarith]; nlinarith only [eqQ]
  have strong : 3/(4*(Z:ℚ))<1-(G:ℚ)/Y := by
    rw [identity,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr yz) (show 0≤(Z:ℚ)-3 by linarith),
      mul_nonneg (sub_nonneg.mpr z8) (le_of_lt zp),zp]
  have denom : 0<3*(4*(Z:ℚ)-2) := by linarith
  have weak : (8:ℚ)/(3*(4*(Z:ℚ)-2))<3/(4*(Z:ℚ)) := by
    rw [div_lt_div_iff₀ denom (by positivity)]; linarith
  have zpwr : (2:ℚ)^(T+2)=4*(Z:ℚ) := by dsimp [Z]; push_cast; rw [pow_add]; ring
  rw [zpwr] at tail
  linarith only [gap,tail,strong,weak]

end MersenneLayer

namespace FixedThreeForest
open Finset

theorem flat_layer {W} (h : Rules W) {m d k g : ℕ} (hm : 0 < m) (hg : g ∣ m)
    (big : 3 ≤ d) (less : d ≤ k)
    (eqn : (2^d+1)*g=2^d*2^k+1)
    (below : mass W m < 2*m) (simple : ∀ p, p.Prime → 5 ≤ p → W p m ≤ 1) :
    W 3 g=0 → (2^(d+1)-1).Prime ∧ 1 ≤ W (2^(d+1)-1) g := by
  intro hzero
  have pg : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.mul_zero] at eqn
    omega
  have lower := mass_ge h pg
  have upper := local_deficiency h hm.ne' hg below
  simp only [mass,hzero,pow_zero,mul_one] at lower upper
  have pp : 1 < 2^d := one_lt_pow₀ (by decide) (by omega)
  have gy : g ≤ 2^k := by nlinarith only [eqn,pp]
  have yg : 2^k < 2*g := by nlinarith only [eqn,pp,pg]
  have same : W 2 g=k := by
    rcases lt_trichotomy (W 2 g) k with hl|eq|hl
    · have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show W 2 g+1 ≤ k by omega)
      rw [pow_succ] at p; omega
    · exact eq
    · have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ W 2 g by omega)
      rw [pow_succ] at p; omega
  obtain ⟨L,hL,cnt,bal⟩ := occurrence_list h g pg
  have nd : L.Nodup := List.nodup_iff_count_le_one.mpr (fun p => by
    by_cases hp : p∈L
    · obtain ⟨pr,p5⟩:=hL p hp
      rw [cnt p pr p5]
      exact (weight_mono h p hm.ne' hg).trans (simple p pr p5)
    · simp [List.count_eq_zero_of_not_mem hp])
  have eqprod : g*(∏q ∈ L.toFinset, (q+1)) = 2^k*(∏q ∈ L.toFinset, q) := by
    rw [List.prod_toFinset _ nd, List.prod_toFinset _ nd]
    simpa [same,hzero] using bal
  have elem := MersenneLayer.necessary_endpoint (P:=L.toFinset) big
    (Nat.pow_le_pow_right (by decide) less) eqn (fun q hq => by
      obtain ⟨qr,qs⟩ := hL q (List.mem_toFinset.mp hq)
      exact ⟨qr,by omega⟩) ⟨k,rfl⟩ eqprod
  have hmemb := List.mem_toFinset.mp elem
  obtain ⟨prime,low⟩ := hL _ hmemb
  exact ⟨prime, (cnt _ prime low) ▸ (List.count_pos_iff.mpr hmemb)⟩

private lemma seed17 {W} (h : Rules W) : W 3 17=2 := by
  rw [h.shift 3 17 (by decide) (by decide)]
  change W 3 (2*(3*3))+0=2
  rw [h.mult 3 2 (3*3) (by decide) (by decide), h.mult 3 3 3 (by decide) (by decide),
      h.two,h.three]
  decide

/-- With a flat ternary weight for 2^(4u)+1, its factor past 17 must
  use the Mersenne prime 31 in its expansion. The factor need not contain 31
  as an ordinary prime divisor. -/
theorem flat_17_forces_31 {W} (h : Rules W) {m u g : ℕ}
    (hm : 0 < m) (hg : g ∣ m) (hu : 2 ≤ u) (hfac : 17*g=2^(4*u)+1)
    (below : mass W m < 2*m) (simple : ∀ p, p.Prime → 5 ≤ p → W p m ≤ 1)
    (flat : W 3 (2^(4*u)+1)=2) : 1 ≤ W 31 g := by
  have gp : g≠0 := by intro e; simp [e] at hfac
  have gz : W 3 g = 0 := by
    rw [←hfac,h.mult 3 17 g (by decide) gp,seed17 h] at flat
    omega
  let k := 4*(u-1)
  have step : 4+k=4*u := by dsimp [k]; omega
  have kbig : 4 ≤ k := by dsimp [k]; omega
  have eqn : (2^4+1)*g=2^4*2^k+1 := by
    rw [←pow_add,step]
    exact hfac
  exact (flat_layer h hm hg (by decide : 3 ≤ 4) kbig eqn below simple gz).2

end FixedThreeForest

namespace FixedThreePrimeLayers

def quotient (p : ℕ) := (16^p+1)/17

lemma quotient_eq {p : ℕ} (hp : Odd p) : 17*quotient p=16^p+1 := by
  apply Nat.mul_div_cancel'
  simpa only [one_pow] using hp.nat_add_dvd_pow_add_pow 16 1

lemma binary_contains {m p : ℕ} (hm : Odd m) (hd : p∣m) : 16^p+1 ∣ 2^(4*m)+1 := by
  obtain ⟨k,rfl⟩:=hd
  have ko : Odd k := (Nat.odd_mul.mp hm).2
  have form : 2^(4*(p*k))=(16^p)^k := by rw [← pow_mul,← show (2:ℕ)^4=16 by decide,← pow_mul]
  simpa only [form,one_pow] using (show 16^p+1 ∣ (16^p)^k+1 by simpa only [one_pow] using ko.nat_add_dvd_pow_add_pow (16^p) 1)

/-- A common prime in different prime-index Fermat factors must be 17. -/
theorem common_prime {p q r : ℕ} (ppr : p.Prime) (qpr : q.Prime) (rpr : r.Prime)
    (po : Odd p) (qo : Odd q) (pq : p≠q) (hp : r ∣ 16^p+1) (hq : r ∣ 16^q+1) : r=17 := by
  have period {k : ℕ} (ko : Odd k) (hit : r ∣ 16^k+1) : orderOf (-16 : ZMod r) ∣ k := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    push_cast at hz
    apply orderOf_dvd_of_pow_eq_one
    rw [ko.neg_pow]
    linear_combination -hz
  have both := Nat.eq_one_of_dvd_coprimes ((Nat.coprime_primes ppr qpr).mpr pq) (period po hp) (period qo hq)
  have root := orderOf_eq_one_iff.mp both
  have hz : ((17 : ℕ) : ZMod r)=0 := by push_cast; linear_combination -root
  exact (Nat.prime_dvd_prime_iff_eq rpr (by decide : Nat.Prime 17)).mp ((ZMod.natCast_eq_zero_iff 17 r).mp hz)

/-- Distinct prime-index quotients are coprime, and their product divides the
binary seed, provided that the seed contains only one copy of 17. -/
theorem coprime_and_product {m p q : ℕ} (hm : Odd m) (ppr : p.Prime) (qpr : q.Prime)
    (pq : p≠q) (dp : p∣m) (dq : q∣m) (single : ¬17^2 ∣ 2^(4*m)+1) :
    (quotient p).Coprime (quotient q) ∧ quotient p*quotient q ∣ 2^(4*m)+1 := by
  have po : Odd p := by obtain ⟨k,rfl⟩:=dp; exact (Nat.odd_mul.mp hm).1
  have qo : Odd q := by obtain ⟨k,rfl⟩:=dq; exact (Nat.odd_mul.mp hm).1
  have cores (k : ℕ) (ko : Odd k) : quotient k ∣ 16^k+1 := by rw [←quotient_eq ko]; exact dvd_mul_left _ _
  have seedp := binary_contains hm dp
  have seedq := binary_contains hm dq
  have cop := Nat.coprime_of_dvd (m:=quotient p) (n:=quotient q) (fun r rpr rp rq => by
    have eq := common_prime ppr qpr rpr po qo pq (rp.trans (cores p po)) (rq.trans (cores q qo))
    subst r
    apply single
    apply dvd_trans _ seedp
    rw [←quotient_eq po,pow_two]
    exact Nat.mul_dvd_mul_left _ rp)
  exact ⟨cop,cop.mul_dvd_of_dvd_of_dvd ((cores p po).trans seedp) ((cores q qo).trans seedq)⟩

/-- A unit of any nonnegative completely additive weight can occur in at most
one prime-index quotient when both seed capacity conditions hold. -/
theorem unique_mark {m p q : ℕ} (hm : Odd m) (ppr : p.Prime) (qpr : q.Prime)
    (dp : p∣m) (dq : q∣m) (single : ¬17^2 ∣ 2^(4*m)+1) (w : ℕ→ℕ)
    (add : ∀ x y, x≠0 → y≠0 → w (x*y)=w x+w y) (cap : w (2^(4*m)+1)≤1)
    (wp : 1≤w (quotient p)) (wq : 1≤w (quotient q)) : p=q := by
  by_contra pq
  obtain ⟨_,t,ht⟩ := coprime_and_product hm ppr qpr pq dp dq single
  have pos : quotient p*quotient q*t≠0 := by rw [←ht]; positivity
  have pn : quotient p≠0 := fun eq=>pos (by simp [eq])
  have qn : quotient q≠0 := fun eq=>pos (by simp [eq])
  have tn : t≠0 := fun eq=>pos (by simp [eq])
  rw [ht,add _ _ (mul_ne_zero pn qn) tn,add _ _ pn qn] at cap
  omega

end FixedThreePrimeLayers

namespace FixedThreePrimeLayers

/-- A single mark at the base 17 suffices to rule out its square in the seed. -/
theorem no_square_seventeen {n : ℕ} (hn : n≠0) (w : ℕ→ℕ)
    (add : ∀ x y, x≠0 → y≠0 → w (x*y)=w x+w y)
    (self : 1≤w 17) (cap : w n≤1) : ¬17^2 ∣ n := by
  rintro ⟨k,eq⟩
  have hk : k≠0 := fun hz => hn (by simp [eq,hz])
  rw [eq,pow_two,add _ _ (by decide) hk,add 17 17 (by decide) (by decide)] at cap
  omega

end FixedThreePrimeLayers

namespace FixedThreePrimeLayers
open FixedThreeForest

private theorem quotient_dvd {m p : ℕ} (hm : Odd m) (dp : p∣m) : quotient p ∣ quotient m := by
  have po : Odd p := by obtain ⟨t,rfl⟩:=dp; exact (Nat.odd_mul.mp hm).1
  apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 17)
  rw [quotient_eq po,quotient_eq hm]
  simpa only [pow_mul,show (2:ℕ)^4=16 by decide] using binary_contains hm dp

/-- All distinct prime-index quotients occur together after removing the
initial factor 17. -/
theorem all_quotients {m : ℕ} (hm : Odd m) (single : ¬17^2∣2^(4*m)+1) :
    (∏ p∈m.primeFactors, quotient p) ∣ quotient m := by
  have any (S : Finset ℕ) (hs : S ⊆ m.primeFactors) : (∏ p∈S,quotient p) ∣ quotient m := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert p S hout ih =>
      have pm := hs (Finset.mem_insert_self p S)
      have rest (q : ℕ) (hq : q∈S) := hs (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hout]
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (quotient_dvd hm (Nat.dvd_of_mem_primeFactors pm)) (ih rest)
      exact Nat.Coprime.prod_right (fun q hq => (coprime_and_product hm (Nat.prime_of_mem_primeFactors pm)
        (Nat.prime_of_mem_primeFactors (rest q hq)) (fun eq => hout (eq ▸ hq))
        (Nat.dvd_of_mem_primeFactors pm) (Nat.dvd_of_mem_primeFactors (rest q hq)) single).1)
  exact any _ fun _ hp => hp

/-- The ternary charge also bounds the number of distinct prime factors of
`m`, with no assumption that `5 ∤ m`. -/
theorem distinct_budget {W} (h : Rules W) {m M : ℕ} (hm : Odd m) (hM : 0 < M)
    (contains : 2^(4*m)+1 ∣ M) (below : mass W M < 2*M)
    (simple : ∀ p, p.Prime → 5 ≤ p → W p M ≤ 1) :
    m.primeFactors.card+1 ≤ W 3 (2^(4*m)+1) := by
  let A := 2^(4*m)+1
  have pos : 0 < A := by dsimp [A]; positivity
  have initial {j : ℕ} (ho : Odd j) : 17*quotient j=2^(4*j)+1 := by
    simpa only [pow_mul,show (2:ℕ)^4=16 by decide] using quotient_eq ho
  have self : 1 ≤ W 17 17 := by rw [h.shift 17 17 (by decide) (by decide)]; simp
  have cap (q : ℕ) (qp : q.Prime) (q5 : 5 ≤ q) : W q A ≤ 1 :=
    (weight_mono h q hM.ne' contains).trans (simple q qp q5)
  have single := no_square_seventeen pos.ne' (W 17) (h.mult 17) self (cap 17 (by decide) (by decide))
  have qp (j : ℕ) (ho : Odd j) : 0 < quotient j := by
    by_contra! bad
    have hz : quotient j=0 := by omega
    have f := initial ho
    rw [hz,mul_zero] at f
    exact (Nat.succ_ne_zero _) f.symm
  have qdiv (p : ℕ) (hp : p∈m.primeFactors) : quotient p ∣ M := by
    have d := quotient_dvd hm (Nat.dvd_of_mem_primeFactors hp)
    have d' : quotient m ∣ A := by change quotient m ∣ 2^(4*m)+1; rw [←initial hm]; exact dvd_mul_left _ _
    exact d.trans (d'.trans contains)
  have oddP (p : ℕ) (hp : p∈m.primeFactors) : Odd p := by
    obtain ⟨t,ht⟩:=Nat.dvd_of_mem_primeFactors hp
    rw [ht] at hm
    exact (Nat.odd_mul.mp hm).1
  have start : W 3 17=2 := by
    rw [h.shift 3 17 (by decide) (by decide)]
    change W 3 (2*(3*3))+0=2
    rw [h.mult 3 2 (3*3) (by decide) (by decide),h.mult 3 3 3 (by decide) (by decide),h.two,h.three]
    decide
  let Z := m.primeFactors.filter (fun p => W 3 (quotient p)=0)
  have zcap : Z.card ≤ 1 := Finset.card_le_one.mpr (by
    intro p hp q hq
    obtain ⟨pp,pz⟩:=Finset.mem_filter.mp hp
    obtain ⟨pq,qz⟩:=Finset.mem_filter.mp hq
    have mark (i : ℕ) (hi : i∈m.primeFactors) (zero : W 3 (quotient i)=0) : 1 ≤ W 31 (quotient i) := by
      have eq := initial (oddP i hi)
      apply flat_17_forces_31 h hM (qdiv i hi) (Nat.prime_of_mem_primeFactors hi).two_le eq below simple
      rw [←eq,h.mult 3 17 _ (by decide) (qp i (oddP i hi)).ne', start,zero,add_zero]
    exact unique_mark hm (Nat.prime_of_mem_primeFactors pp) (Nat.prime_of_mem_primeFactors pq)
      (Nat.dvd_of_mem_primeFactors pp) (Nat.dvd_of_mem_primeFactors pq) single (W 31) (h.mult 31)
      (cap 31 (by decide) (by decide)) (mark p pp pz) (mark q pq qz))
  have total (S : Finset ℕ) (hs : S ⊆ m.primeFactors) : W 3 (∏p∈S,quotient p)=∑p∈S,W 3 (quotient p) := by
    induction S using Finset.induction_on with
    | empty => have x:=h.mult 3 1 1 (by decide) (by decide); simp at x ⊢; omega
    | insert p S hout ih =>
      have rest (q : ℕ) (hq : q∈S) := hs (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hout,Finset.sum_insert hout,h.mult 3 _ _
        (qp p (oddP p (hs (Finset.mem_insert_self p S)))).ne'
        (Finset.prod_pos (fun q hq => qp q (oddP q (rest q hq)))).ne',ih rest]
  have budget := weight_mono h 3 (qp m hm).ne' (all_quotients hm single)
  rw [total _ (fun _ hp => hp)] at budget
  have sumcard : m.primeFactors.card ≤ Z.card + ∑p∈m.primeFactors,W 3 (quotient p) := by
    have split := Finset.card_filter_add_card_filter_not (s:=m.primeFactors) (p:=fun p => W 3 (quotient p)=0)
    let P := m.primeFactors.filter (fun p => ¬ W 3 (quotient p)=0)
    have posCount : P.card ≤ ∑p∈P,W 3 (quotient p) := by
      simpa using (Finset.sum_le_sum (s:=P) (f:=fun _ => 1) (g:=fun p => W 3 (quotient p))
        (fun p hp => Nat.pos_of_ne_zero (Finset.mem_filter.mp hp).2))
    have inc := Finset.sum_le_sum_of_subset_of_nonneg (s:=P) (t:=m.primeFactors)
      (f:=fun p=>W 3 (quotient p)) (Finset.filter_subset _ _) (by intros; omega)
    change Z.card+P.card=m.primeFactors.card at split
    omega
  rw [←initial hm,h.mult 3 17 _ (by decide) (qp m hm).ne',start]
  omega

end FixedThreePrimeLayers

#print axioms FixedThreePrimeLayers.distinct_budget
