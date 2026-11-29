import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1
import Mathlib

/-!
For every odd index m, all but at most one of the first prime layers
carry at least two units of ternary weight. A one-unit layer must use
both 5 and 7. The single exceptional layer disappears whenever the other
seed has already consumed either mark.
The residue order modulo 5 counts further layers for p ≠ 5. For p = 5, the
preceding index 4·5^(2j+1) is 2 modulo 3 and its successor is composite.
This gives the first layer and a further floor(v_5(m)/2) layers.

The forest identity, first-layer proof and coprime prime-power groups are
from this team's fixed-three work (#66130, #66161 and StrongLayerBudget).
The method for composite successors and the closed forest is due to
@drdedge (#47497). The transfer lemma master_gen is by @adammcarter (#1834),
and the Mersenne tail at 8191 and 131071 is his mersenne_bound7 (8057b6fc489).

The single-charge calculation adjoins 3 to convert its contribution to
a binary forest. The nearby case of a binary seed with odd prime exponent
and missing 7 was studied by @strantalis (6e9f6bb3bac). Here both 5 and
7 are forced for the distinct quotient (16^u+1)/17. David Corley previously
established the specific factor 41 of 3^764+1 (400f44b3127); the fixed
even-exponent corollary uses the entire residue class 4 modulo 8.
-/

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

private theorem flat_forest_set {W} (h : Rules W) {m d k g : ℕ} (hm : 0 < m) (hg : g ∣ m)
    (big : 3 ≤ d) (_less : d ≤ k)
    (eqn : (2^d+1)*g=2^d*2^k+1)
    (below : mass W m < 2*m) (simple : ∀ p, p.Prime → 5 ≤ p → W p m ≤ 1) :
    W 3 g=0 → ∃P : Finset ℕ,
      (∀ q∈P, q.Prime ∧ 3<q) ∧ (∀ q∈P, 1≤W q g) ∧
      g*(∏ q∈P, (q+1))=2^k*(∏ q∈P, q) := by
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
  refine ⟨L.toFinset, ?_, ?_, eqprod⟩
  · intro q hq
    obtain ⟨pq,h5⟩ := hL _ (List.mem_toFinset.mp hq)
    exact ⟨pq,by omega⟩
  · intro q hq
    have m := List.mem_toFinset.mp hq
    obtain ⟨pq,h5⟩ := hL _ m
    exact (cnt _ pq h5) ▸ (List.count_pos_iff.mpr m)

theorem flat_layer {W} (h : Rules W) {m d k g : ℕ} (hm : 0 < m) (hg : g ∣ m)
    (big : 3 ≤ d) (less : d ≤ k)
    (eqn : (2^d+1)*g=2^d*2^k+1)
    (below : mass W m < 2*m) (simple : ∀ p, p.Prime → 5 ≤ p → W p m ≤ 1) :
    W 3 g=0 → (2^(d+1)-1).Prime ∧ 1 ≤ W (2^(d+1)-1) g := by
  intro hzero
  obtain ⟨P,pr,mark,balance⟩ := flat_forest_set h hm hg big less eqn below simple hzero
  have elem := MersenneLayer.necessary_endpoint big (Nat.pow_le_pow_right (by decide) less)
    eqn pr ⟨k,rfl⟩ balance
  exact ⟨(pr _ elem).1, mark _ elem⟩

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
namespace SmoothMersenne
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
theorem mersenne_bound (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * ((8192/8190)*(32768/32767)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  let T := L.filter (fun q => ¬q<8191)
  have member (q : ℕ) (h : q∈T.erase 8191) : q∈L ∧ 131071≤q := by
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp h
    obtain ⟨lq, low⟩ := Finset.mem_filter.mp mem
    refine ⟨lq,?_⟩
    obtain ⟨k,eq⟩ := hLm q lq
    by_contra! small
    have below : k<17 := by
      by_contra! big
      have := Nat.pow_le_pow_right (by decide : 0<2) big
      omega
    have lower : 13≤k := by
      by_contra! h
      have pw := Nat.pow_le_pow_right (by decide : 0<2) (show k≤12 by omega)
      omega
    have qval : 2^k-1=q := by omega
    have pk := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k) (by omega) (qval ▸ hLp q lq)).2
    have valid : ∀ j:Fin 17, j.val.Prime → 13≤j.val → j.val=13 := by decide +kernel
    have keq : k=13 := valid ⟨k,below⟩ pk lower
    rw [keq] at eq
    omega
  have rest : ∏ q∈T.erase 8191, β q ≤ 32768/32767 := by
    have hle : ∏ q ∈ T.erase 8191, β q ≤
        ∏ q ∈ T.erase 8191, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (member q hq).1).1.le)
        (fun q hq => (hLβ q (member q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (member q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (member q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (member q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have htail : T.prod β ≤ (8192/8190)*(32768/32767) := by
    by_cases mem : 8191 ∈ T
    · have lq := (Finset.mem_filter.mp mem).1
      have cap : β 8191 ≤ 8192/8190 := (hLβ 8191 lq).2.trans (by norm_num)
      rw [←Finset.mul_prod_erase T β mem]
      exact mul_le_mul cap rest (Finset.prod_nonneg fun q hq => (hLβ q (member q hq).1).1.le) (by norm_num)
    · rw [Finset.erase_eq_of_notMem mem] at rest
      exact rest.trans (by norm_num)
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity


end SmoothMersenne
namespace NoFlat
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def bound (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)
def w487 : ℚ := (488/487)*(4001/3999)
def w61 : ℚ := (62/61)*w487
def w31 : ℚ := (32/31)*w61
def w127 : ℚ := (128/127)*(1778/1776)
def w (q : ℕ) : ℚ :=
  if q≤16 then 1 else if q=31 then w31 else if q=61 then w61 else
    if q=127 then w127 else if q=487 then w487 else bound q

theorem wb {q : ℕ} (hq : 16<q) : 1+1/(q:ℚ) ≤ w q ∧ w q ≤ bound q := by
  by_cases e : q=31
  · subst q; decide +kernel
  by_cases f : q=61
  · subst q; decide +kernel
  by_cases g : q=127
  · subst q; decide +kernel
  by_cases j : q=487
  · subst q; decide +kernel
  simpa [w,not_le.mpr hq,e,f,g,j,bound] using one_add_le_B (p:=q) (by omega : 2≤q)

private theorem donor {c p b : ℕ} {E : ℕ → Prop} (hc : 0<c)
    (hp : p.Prime) (hd : c∣p+1) (three : ¬3∣p+1)
    (cert : ∀ j : Fin (b/c+2), (c*j.val-1).Prime → ¬3∣c*j.val → E (c*j.val-1) ∨ b≤c*j.val-1) :
    E p ∨ b≤p := by
  by_cases high : b≤p
  · exact Or.inr high
  obtain ⟨j,hj⟩ := hd
  have jd : j≤b/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm,←hj]; omega)
  have eq : c*j-1=p := by omega
  simpa only [eq] using cert ⟨j,by omega⟩ (eq ▸ hp) (hj ▸ three)

set_option maxRecDepth 12000 in
theorem transfer {p c : ℕ} (pp : p.Prime) (pl : 16<p) (cl : 16<c)
    (d : c∣p+1) (three : ¬3∣p+1) (sp : w c ≠ bound c) :
    (1+1/(c:ℚ))*w p ≤ w c := by
  have general {b : ℕ} (hb : 2≤b) (le : b≤p) : w p ≤ bound b :=
    (wb pl).2.trans (B_anti hb le)
  have mul (a : ℕ) (v : ℚ) (h : w p ≤ v) : (1+1/(a:ℚ))*w p ≤ (1+1/(a:ℚ))*v :=
    mul_le_mul_of_nonneg_left h (by positivity)
  by_cases e : c=31
  · subst c
    have any := donor (E:=fun q=>q=61) (b:=433) (by decide : 0<31) pp d three (by decide +kernel)
    rcases any with t|t
    · subst p; decide +kernel
    · exact (mul 31 _ (general (by decide : 2≤433) t)).trans (by decide +kernel)
  by_cases f : c=61
  · subst c
    have any := donor (E:=fun q=>q=487) (b:=853) (by decide : 0<61) pp d three (by decide +kernel)
    rcases any with t|t
    · subst p; decide +kernel
    · exact (mul 61 _ (general (by decide : 2≤853) t)).trans (by decide +kernel)
  by_cases g : c=127
  · subst c
    have any := donor (E:=fun _=>False) (b:=1777) (by decide : 0<127) pp d three (by decide +kernel)
    exact (mul 127 _ (general (by decide : 2≤1777) (any.resolve_left id))).trans (by decide +kernel)
  by_cases j : c=487
  · subst c
    have any := donor (E:=fun _=>False) (b:=4000) (by decide : 0<487) pp d three (by decide +kernel)
    exact (mul 487 _ (general (by decide : 2≤4000) (any.resolve_left id))).trans (by decide +kernel)
  exact False.elim (sp (by simp [w,not_le.mpr cl,e,f,g,j]))

theorem impossible {G Y : ℕ} {P : Finset ℕ} (big : 256≤Y)
    (factor : 17*G=16*Y+1) (pr : ∀q∈P,q.Prime ∧ 3<q) (power : ∃v : ℕ, Y=2^v)
    (balance : G*(∏q∈P,(q+1))=Y*(∏q∈P,q)) : False := by
  classical
  have pp (q) (h:q∈P) : q.Prime ∧ q≠2 := ⟨(pr q h).1,by have := (pr q h).2; omega⟩
  have only2 (q : ℕ) (pq:q.Prime) (d:q∣Y) : q∈({2}:Finset ℕ) := by
    obtain ⟨v,hv⟩:=power
    rw [hv] at d
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d))
  have clean (p : ℕ) (hp : p∈P) : ¬3∣p+1 := by
    intro bad
    have div : 3∣G*(∏q∈P,(q+1)) :=
      (bad.trans (dvd_prod_of_mem (fun q=>q+1) hp)).trans (dvd_mul_left _ _)
    rw [balance] at div
    rcases Nat.prime_three.dvd_mul.mp div with d|d
    · exact (by decide : 3 ∉ ({2}:Finset ℕ)) (only2 3 Nat.prime_three d)
    · obtain ⟨q,hq,dq⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp d
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr q hq).1).mp dq
      have := (pr q hq).2
      omega
  have floorP (q : ℕ) (hq : q∈P) : 16<q := by
    have pos := prod_pos (f:=fun x : ℕ => x) (s:=P.erase q) (fun p hp => (pr p (mem_of_mem_erase hp)).1.pos)
    have inc : (∏p∈P.erase q,p)≤∏p∈P.erase q,(p+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
    have eq := balance
    rw [←mul_prod_erase P (fun p=>p+1) hq,←mul_prod_erase P (fun p=>p) hq] at eq
    have t := Nat.mul_le_mul_left (G*(q+1)) inc
    have qb : G*(q+1) ≤ Y*q := Nat.le_of_mul_le_mul_right (by
      simpa only [mul_assoc] using t.trans_eq (by simpa only [mul_assoc] using eq)) pos
    by_contra! small
    have gy : G≤Y := by omega
    have d := Nat.mul_le_mul_left (Y-G) small
    have s := Nat.sub_add_cancel gy
    nlinarith only [qb, factor, d, congrArg (·*q) s, congrArg (16*·) s]
  have twice : (2^0+1)*G*(∏p∈P,(p+1))=2^(0+1)*Y*(∏p∈P,p) := by
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) balance
  have yp : 0<Y := by omega
  obtain ⟨L,sub,leaf,low⟩ := master_gen (m:=0) pp only2 yp twice w
    (fun q hq => wb (floorP q hq))
    (fun p hp c hc d _ sp => transfer (pr p hp).1 (floorP p hp) (floorP c hc) d (clean p hp) sp)
  have mers (q : ℕ) (hq : q∈L) : ∃k,q+1=2^k := by
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q) ?_⟩
    intro p hp hd
    by_contra no
    exact no (mem_singleton.mp (leaf q hq p hp no hd))
  have lim := SmoothMersenne.mersenne_bound w L (fun q hq => (pr q (sub hq)).1) mers
    (fun q hq => ⟨lt_of_lt_of_le (by positivity : (0:ℚ)<1+1/(q:ℚ)) (wb (floorP q (sub hq))).1,
      (wb (floorP q (sub hq))).2⟩) (by decide +kernel)
  have cap : (∏q∈L,w q) < 256/241 := lim.trans_lt (by decide +kernel)
  have rhs : 1≤((G:ℚ)/Y)*(∏q∈L,w q) := by norm_num at low; linarith only [low]
  have gp : 0<G := by omega
  have gy : (0:ℚ)<(G:ℚ)/Y := by positivity
  have gt := rhs.trans_lt (mul_lt_mul_of_pos_left cap gy)
  have eq : (17:ℚ)*G=16*Y+1 := by exact_mod_cast factor
  have bound : (256:ℚ)≤Y := by exact_mod_cast big
  field_simp at gt
  linarith

end NoFlat

namespace FixedThreeForest
/-- Every nontrivial odd multiple of the exponent four adds ternary weight to
the base seed 17, provided the full expansion is simple and deficient. -/
theorem no_flat_at_four {W} (h : Rules W) {m u g : ℕ}
    (hm : 0 < m) (hg : g ∣ m) (hu : 3 ≤ u) (hfac : 17*g=2^(4*u)+1)
    (below : mass W m < 2*m) (simple : ∀ p, p.Prime → 5 ≤ p → W p m ≤ 1) : 1 ≤ W 3 g := by
  by_contra! zero
  have gz : W 3 g=0 := by omega
  let k := 4*(u-1)
  have ky : 8≤k := by dsimp [k]; omega
  have eqn : (2^4+1)*g=2^4*2^k+1 := by
    rw [←pow_add,show 4+k=4*u by dsimp [k]; omega]
    exact hfac
  obtain ⟨P,pr,_,eq⟩ := flat_forest_set h hm hg (by decide : 3≤4) (by omega : 4≤k)
    eqn below simple gz
  exact NoFlat.impossible (Nat.pow_le_pow_right (by decide : 0<2) ky) eqn pr ⟨k,rfl⟩ eq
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

end FixedThreePrimeLayers

namespace FixedThreeForest
private theorem nonzero_layer {W} (h : Rules W) {m d k g : ℕ} (hm : 0 < m) (hg : g ∣ m)
    (big : 6 ≤ d) (less : d ≤ k) (composite : ¬(d+1).Prime)
    (eqn : (2^d+1)*g=2^d*2^k+1)
    (below : mass W m < 2*m) (simple : ∀ p, p.Prime → 5 ≤ p → W p m ≤ 1) :
    1 ≤ W 3 g := by
  by_contra! zero
  have prime := (flat_layer h hm hg (by omega) less eqn below simple (by omega)).1
  exact composite (Nat.Prime.of_mersenne prime)

end FixedThreeForest

namespace FixedThreeForest

private lemma binary_dvd (b u : ℕ) (hu : Odd u) : 2^b+1 ∣ 2^(b*u)+1 := by
  simpa only [pow_mul,one_pow] using hu.nat_add_dvd_pow_add_pow (2^b) 1

/-- Multiplying a binary exponent by an odd factor strictly increases its
ternary weight whenever its predecessor exponent is greater than four and
is four modulo five. -/
theorem step_five {W} (h : Rules W) {M b u : ℕ} (hm : 0 < M)
    (below : mass W M < 2*M) (simple : ∀ p, p.Prime → 5 ≤ p → W p M ≤ 1)
    (hb : 6 ≤ b) (hb5 : b%5=4) (hu : Odd u) (hu2 : 2 ≤ u)
    (contains : 2^(b*u)+1 ∣ M) :
    W 3 (2^b+1)+1 ≤ W 3 (2^(b*u)+1) := by
  obtain ⟨g,eqn⟩ := binary_dvd b u hu
  have hm5 : 5 ∣ b+1 := by omega
  have comp := Nat.not_prime_of_dvd_of_lt hm5 (by decide) (by omega)
  let k := b*(u-1)
  have hu1 : u-1+1=u := by omega
  have bk : b+k=b*u := by dsimp [k]; nlinarith only [congrArg (b*·) hu1]
  have b_le_k : b ≤ k := by dsimp [k]; exact (by simpa using Nat.mul_le_mul_left b (show 1 ≤ u-1 by omega))
  have sub : g ∣ M := (show g ∣ 2^(b*u)+1 by rw [eqn]; exact dvd_mul_left _ _).trans contains
  have layer := nonzero_layer h hm sub hb b_le_k comp
    (by rw [← pow_add,bk,eqn]) below simple
  have gpos : g≠0 := fun eq => hm.ne' (by simpa [eq] using sub)
  rw [eqn,h.mult _ _ _ (by positivity) gpos]
  omega

theorem step_composite {W} (h : Rules W) {M b u : ℕ} (hm : 0 < M)
    (below : mass W M < 2*M) (simple : ∀ p, p.Prime → 5 ≤ p → W p M ≤ 1)
    (hb : 6 ≤ b) (comp : ¬(b+1).Prime) (hu : Odd u) (hu2 : 2 ≤ u)
    (contains : 2^(b*u)+1 ∣ M) :
    W 3 (2^b+1)+1 ≤ W 3 (2^(b*u)+1) := by
  obtain ⟨g,eqn⟩ := binary_dvd b u hu
  let k := b*(u-1)
  have hu1 : u-1+1=u := by omega
  have bk : b+k=b*u := by dsimp [k]; nlinarith only [congrArg (b*·) hu1]
  have b_le_k : b ≤ k := by dsimp [k]; exact (by simpa using Nat.mul_le_mul_left b (show 1 ≤ u-1 by omega))
  have sub : g ∣ M := (show g ∣ 2^(b*u)+1 by rw [eqn]; exact dvd_mul_left _ _).trans contains
  have layer := nonzero_layer h hm sub hb b_le_k comp
    (by rw [← pow_add,bk,eqn]) below simple
  have gpos : g≠0 := fun eq => hm.ne' (by simpa [eq] using sub)
  rw [eqn,h.mult _ _ _ (by positivity) gpos]
  omega


end FixedThreeForest
namespace FixedThreePrimeLayers
open FixedThreeForest

/-- The multiplicative order of a nonzero class modulo 5, as an explicit table. -/
def residuePeriod (p : ℕ) := if p%5=1 then 1 else if p%5=4 then 2 else 4

private lemma period_positive (p : ℕ) : 0 < residuePeriod p := by
  unfold residuePeriod
  split_ifs <;> decide

private lemma period_power {p : ℕ} (off : ¬5∣p) : p^(residuePeriod p)%5=1 := by
  have non : p%5 ≠ 0 := fun hz => off (Nat.dvd_of_mod_eq_zero hz)
  have lt := Nat.mod_lt p (by decide : 0<5)
  rw [Nat.pow_mod]
  unfold residuePeriod
  generalize he : p%5 = r at *
  interval_cases r <;> norm_num at *

private lemma quotient_pos {k : ℕ} (odd : Odd k) : 0 < quotient k := by
  have h := quotient_eq odd
  by_contra! notpos
  have : quotient k = 0 := by omega
  simp [this] at h

private lemma seed_eq {p : ℕ} (hp : Odd p) : 17*quotient p=2^(4*p)+1 := by
  simpa only [pow_mul,show (2:ℕ)^4=16 by decide] using quotient_eq hp

private lemma prime_power_coprime {m p q : ℕ} (hm : Odd m) (sp : ¬17^2∣2^(4*m)+1)
    (pp : p.Prime) (qp : q.Prime) (ne : p≠q) :
    (quotient (p^m.factorization p)).Coprime (quotient (q^m.factorization q)) := by
  let x := p^m.factorization p
  let y := q^m.factorization q
  have dx : x∣m := Nat.ordProj_dvd _ _
  have dy : y∣m := Nat.ordProj_dvd _ _
  have ox : Odd x := by obtain ⟨v,hv⟩:=dx; exact (Nat.odd_mul.mp (hv ▸ hm)).1
  have oy : Odd y := by obtain ⟨v,hv⟩:=dy; exact (Nat.odd_mul.mp (hv ▸ hm)).1
  have cop : x.Coprime y := ((Nat.coprime_primes pp qp).mpr ne).pow _ _
  apply Nat.coprime_of_dvd
  intro r rp rx ry
  have period {k : ℕ} (odd : Odd k) (hit : r∣quotient k) : orderOf (-16 : ZMod r) ∣ k := by
    have dv : r∣16^k+1 := (quotient_eq odd) ▸ hit.mul_left 17
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    push_cast at hz
    apply orderOf_dvd_of_pow_eq_one
    rw [odd.neg_pow]
    linear_combination -hz
  have both := Nat.eq_one_of_dvd_coprimes cop (period ox rx) (period oy ry)
  have root := orderOf_eq_one_iff.mp both
  have hz : ((17 : ℕ) : ZMod r)=0 := by push_cast; linear_combination -root
  have e := (Nat.prime_dvd_prime_iff_eq rp (by decide : Nat.Prime 17)).mp ((ZMod.natCast_eq_zero_iff 17 r).mp hz)
  subst r
  apply sp
  apply dvd_trans _ (binary_contains hm dx)
  rw [←quotient_eq ox,pow_two]
  exact Nat.mul_dvd_mul_left _ rx

private lemma all_powers {m : ℕ} (hm : Odd m) (sp : ¬17^2∣2^(4*m)+1) :
    (∏ p∈m.primeFactors, quotient (p^m.factorization p)) ∣ quotient m := by
  have each (p : ℕ) : p^m.factorization p ∣ m := Nat.ordProj_dvd _ _
  have any (S : Finset ℕ) (hs : S ⊆ m.primeFactors) :
      (∏ p∈S,quotient (p^m.factorization p)) ∣ quotient m := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert p S hout ih =>
      have pm := hs (Finset.mem_insert_self p S)
      have rest (q : ℕ) (hq : q∈S) := hs (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hout]
      apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ (quotient_dvd hm (each p)) (ih rest)
      exact Nat.Coprime.prod_right (fun q hq => prime_power_coprime hm sp (Nat.prime_of_mem_primeFactors pm)
        (Nat.prime_of_mem_primeFactors (rest q hq)) (fun eq => hout (eq ▸ hq)))
  exact any _ fun _ hp => hp

private lemma layer_increment {W} (h : Rules W) {M m p e : ℕ} (hm : Odd m) (hM : 0<M)
    (contains : 2^(4*m)+1 ∣ M) (below : mass W M < 2*M)
    (simple : ∀ p, p.Prime → 5 ≤ p → W p M ≤ 1) (hp : 2≤p) (po : Odd p)
    (off : ¬5∣p) (ppe : p^e∣m) (ep : 1≤e) :
    W 3 (quotient p) + (e-1)/residuePeriod p ≤ W 3 (quotient (p^e)) := by
  let o := residuePeriod p
  have op : 1 ≤ o := period_positive p
  let f (j : ℕ) := W 3 (2^(4*(p^j))+1)
  have mono {i j : ℕ} (le : i≤j) : f i ≤ f j := by
    apply weight_mono h 3 (by positivity : 2^(4*(p^j))+1 ≠ 0)
    simpa only [pow_mul,show (2:ℕ)^4=16 by decide] using binary_contains (m:=p^j) po.pow (pow_dvd_pow p le)
  have grow (t : ℕ) (last : o*t+1 ≤ e) : f 1 + t ≤ f (o*t+1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have small : o*t+1 ≤ o*(t+1) := by rw [Nat.mul_add]; simp; omega
      have old := ih (by omega)
      let b := 4*p^(o*(t+1))
      have pospow : 1≤o*(t+1) := Nat.mul_pos (by omega) (Nat.succ_pos t)
      have bb : 6≤b := by
        have lower := Nat.pow_le_pow_right (by omega : 0 < p) pospow
        simp only [pow_one] at lower
        dsimp only [b]; omega
      have bm : b%5=4 := by
        dsimp only [b]
        rw [pow_mul,Nat.mul_mod,Nat.pow_mod,period_power off]
        simp
      have final : 2^(b*p)+1∣M := by
        have pkm : p^(o*(t+1)+1)∣m := (pow_dvd_pow p last).trans ppe
        have db := (binary_contains hm pkm).trans contains
        simpa only [b,pow_succ,Nat.mul_assoc,pow_mul 2 4,show (2:ℕ)^4=16 by decide] using db
      have step := FixedThreeForest.step_five h hM below simple bb bm po hp final
      change W 3 (2^(4*p^(o*(t+1)))+1) + 1 ≤ _ at step
      have step' : f (o*(t+1))+1 ≤ f (o*(t+1)+1) := by
        simpa only [f,b,pow_succ,Nat.mul_assoc] using step
      have mid := mono small
      omega
  have small : o*((e-1)/o)+1 ≤ e := by
    have d := Nat.mul_div_le (e-1) o
    omega
  have bound := (grow ((e-1)/o) small).trans (mono small)
  have id (k : ℕ) (ok : Odd k) : W 3 (2^(4*k)+1) = W 3 17 + W 3 (quotient k) := by
    rw [←seed_eq ok,h.mult _ _ _ (by decide) (quotient_pos ok).ne']
  simp only [f,pow_one,id p po,id (p^e) po.pow] at bound
  change W 3 (quotient p)+(e-1)/o ≤ W 3 (quotient (p^e))
  omega

theorem residuePeriod_eq_order {p : ℕ} (off : ¬5∣p) : residuePeriod p = orderOf (p : ZMod 5) := by
  have tab (j : ℕ) (j0 : 0<j) (j5 : j<5) :
      orderOf (j : ZMod 5) = if j=1 then 1 else if j=4 then 2 else 4 := by
    interval_cases j <;> apply (orderOf_eq_iff (by decide)).mpr
    all_goals
      refine ⟨by decide,?_⟩
      intro k hk h0
      have ub : k ≤ 3 := by norm_num at hk; omega
      interval_cases k <;> first | decide | norm_num at hk
  have pos : 0<p%5 := Nat.pos_of_ne_zero (fun hz => off (Nat.dvd_of_mod_eq_zero hz))
  have H := tab (p%5) pos (Nat.mod_lt _ (by decide))
  simpa only [ZMod.natCast_mod,residuePeriod] using H.symm

private theorem sum_family {W} (h : Rules W) {m M : ℕ} (hm : Odd m) (hM : 0 < M)
    (contains : 2^(4*m)+1 ∣ M) 
    (simple : ∀ p, p.Prime → 5 ≤ p → W p M ≤ 1)
    {cost : ℕ → ℕ} (charge : ∀ p ∈ m.primeFactors,
      cost p ≤ W 3 (quotient (p^m.factorization p))) :
    (∑ p∈m.primeFactors, cost p) + 2 ≤ W 3 (2^(4*m)+1) := by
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
  have oddP (p : ℕ) (hp : p∈m.primeFactors) : Odd p := by
    obtain ⟨t,ht⟩:=Nat.dvd_of_mem_primeFactors hp
    rw [ht] at hm
    exact (Nat.odd_mul.mp hm).1
  have start : W 3 17=2 := by
    rw [h.shift 3 17 (by decide) (by decide)]
    change W 3 (2*(3*3))+0=2
    rw [h.mult 3 2 (3*3) (by decide) (by decide),h.mult 3 3 3 (by decide) (by decide),h.two,h.three]
    decide
  let F (p : ℕ) := quotient (p^m.factorization p)
  have nz (p : ℕ) (hp : p∈m.primeFactors) : F p ≠ 0 := (quotient_pos (oddP p hp).pow).ne'
  have add (S : Finset ℕ) (hs : S⊆m.primeFactors) : W 3 (∏ p∈S,F p) = ∑p∈S,W 3 (F p) := by
    induction S using Finset.induction_on with
    | empty => have x:=h.mult 3 1 1 (by decide) (by decide); simp at x ⊢; omega
    | insert p S hout ih =>
      have rest (q : ℕ) (hq : q∈S) := hs (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hout,Finset.sum_insert hout,h.mult 3 _ _ (nz p (hs (Finset.mem_insert_self p S)))
        (Finset.prod_pos (fun q hq => Nat.pos_of_ne_zero (nz q (rest q hq)))).ne',ih rest]
  have upper := weight_mono h 3 (qp m hm).ne' (all_powers hm single)
  change W 3 (∏ p∈m.primeFactors,F p) ≤ W 3 (quotient m) at upper
  rw [add _ (fun _ hp => hp)] at upper
  have result := (Finset.sum_le_sum charge).trans upper
  rw [←initial hm,h.mult 3 17 _ (by decide) (qp m hm).ne',start]
  omega

private theorem five_increment {W} (h : Rules W) {M m e : ℕ} (hm : Odd m) (hM : 0<M)
    (contains : 2^(4*m)+1 ∣ M) (below : mass W M < 2*M)
    (simple : ∀ p, p.Prime → 5 ≤ p → W p M ≤ 1) (ppe : 5^e∣m) (ep : 1≤e) :
    W 3 (quotient 5) + e/2 ≤ W 3 (quotient (5^e)) := by
  let f (j : ℕ) := W 3 (2^(4*(5^j))+1)
  have mono {i j : ℕ} (le : i≤j) : f i ≤ f j := by
    apply weight_mono h 3 (by positivity : 2^(4*(5^j))+1 ≠ 0)
    simpa only [pow_mul,show (2:ℕ)^4=16 by decide] using
      binary_contains (m:=5^j) ((by decide : Odd 5).pow) (pow_dvd_pow 5 le)
  have step (t : ℕ) (last : 2*t+2≤e) : f (2*t+1)+1 ≤ f (2*t+2) := by
    let b := 4*5^(2*t+1)
    have lower := Nat.pow_le_pow_right (by decide : 0<5) (show 1≤2*t+1 by omega)
    have bb : 6≤b := by dsimp [b]; simp only [pow_one] at lower; omega
    have residue : b%3=2 := by
      dsimp only [b]
      rw [pow_succ,pow_mul,Nat.mul_mod,Nat.mul_mod ((5^2)^t) 5,Nat.pow_mod]
      norm_num
    have comp := Nat.not_prime_of_dvd_of_lt (show 3∣b+1 by omega) (by decide) (by omega)
    have final : 2^(b*5)+1∣M := by
      have db := (binary_contains hm ((pow_dvd_pow 5 last).trans ppe)).trans contains
      simpa only [b,show 2*t+2=2*t+1+1 by omega,pow_succ,Nat.mul_assoc,
        pow_mul 2 4,show (2:ℕ)^4=16 by decide] using db
    have inc := FixedThreeForest.step_composite h hM below simple bb comp (by decide : Odd 5) (by decide) final
    simpa only [f,b,show 2*t+2=2*t+1+1 by omega,pow_succ,Nat.mul_assoc] using inc
  have grow (t : ℕ) (last : 2*t+2 ≤ e) : f 1+(t+1) ≤ f (2*t+2) := by
    induction t with
    | zero => simpa using step 0 last
    | succ t ih =>
      have prior := ih (by omega)
      have mid := mono (show 2*t+2 ≤ 2*(t+1)+1 by omega)
      have inc := step (t+1) last
      omega
  have bound : f 1 + e/2 ≤ f e := by
    by_cases two : 2≤e
    · let t := e/2-1
      have idx : 2*t+2 ≤ e := by dsimp [t]; omega
      have count : t+1=e/2 := by dsimp [t]; omega
      simpa only [count] using (grow t idx).trans (mono idx)
    · have one : e=1 := by omega
      simp [one]
  have id (k : ℕ) (ok : Odd k) : W 3 (2^(4*k)+1) = W 3 17 + W 3 (quotient k) := by
    rw [←seed_eq ok,h.mult _ _ _ (by decide) (quotient_pos ok).ne']
  have odd5 : Odd 5 := by decide
  simp only [f,pow_one,id 5 odd5,id (5^e) odd5.pow] at bound
  omega

/-- All odd indices are allowed. The prime 5 earns the first layer and then
the even-numbered steps. Every other prime earns one layer per full cycle
of its residue modulo five, starting at the first step. -/
theorem multiplicities_at_all_odd_indices {W} (h : Rules W) {m M : ℕ} (hm : Odd m) (hM : 0<M)
    (contains : 2^(4*m)+1 ∣ M) (below : mass W M < 2*M)
    (simple : ∀ p, p.Prime → 5 ≤ p → W p M ≤ 1) :
    (∑ p∈m.primeFactors, if p=5 then 1 + m.factorization p/2
      else m.factorization p ⌈/⌉ orderOf (p : ZMod 5)) + 2 ≤ W 3 (2^(4*m)+1) := by
  apply sum_family h hm hM contains simple
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have dv := Nat.dvd_of_mem_primeFactors hp
  have po : Odd p := by obtain ⟨t,ht⟩:=dv; exact (Nat.odd_mul.mp (ht ▸ hm)).1
  have p3 : 3 ≤ p := by have := pr.two_le; obtain ⟨t,ht⟩:=po; omega
  have eq := seed_eq po
  have sub : quotient p∣M := (show quotient p ∣ 2^(4*p)+1 by rw [←eq]; exact dvd_mul_left _ _).trans
    ((show 2^(4*p)+1 ∣ 2^(4*m)+1 by simpa only [pow_mul,show (2:ℕ)^4=16 by decide] using binary_contains hm dv).trans contains)
  have first := no_flat_at_four h hM sub p3 eq below simple
  have ep := pr.factorization_pos_of_dvd hm.pos.ne' dv
  by_cases five : p=5
  · subst p
    simp only [if_true]
    have H := five_increment h hm hM contains below simple (Nat.ordProj_dvd m 5) ep
    omega
  · rw [if_neg five]
    have off : ¬5∣p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pr).not.mpr (Ne.symm five)
    have H := layer_increment h hm hM contains below simple pr.two_le po off (Nat.ordProj_dvd m p) ep
    rw [←residuePeriod_eq_order off,Nat.ceilDiv_eq_add_pred_div,
      show m.factorization p+residuePeriod p-1=(m.factorization p-1)+residuePeriod p by omega,
      Nat.add_div_right _ (period_positive p)]
    omega

end FixedThreePrimeLayers
#print axioms FixedThreePrimeLayers.multiplicities_at_all_odd_indices

namespace FixedThreePrimeLayers
open FixedThreeForest

/-- Count all positive i < e for which the successor of the prefix 4*p^i
is composite. Multiple divisors of one successor charge just one step. -/
def compositeSteps (p e : ℕ) : ℕ :=
  ((Finset.range (e-1)).filter (fun i => ¬ (4*p^(i+1)+1).Prime)).card

private theorem count_composites {W} (h : Rules W) {M m p e : ℕ} (hm : Odd m) (hM : 0<M)
    (contains : 2^(4*m)+1 ∣ M) (below : mass W M < 2*M)
    (simple : ∀ p, p.Prime → 5 ≤ p → W p M ≤ 1)
    (hp : 2≤p) (po : Odd p) (ppe : p^e∣m) (ep : 1≤e) :
    W 3 (quotient p) + compositeSteps p e ≤ W 3 (quotient (p^e)) := by
  let f (j : ℕ) := W 3 (2^(4*(p^j))+1)
  let paid (t : ℕ) := ¬(4*p^(t+1)+1).Prime
  let charges (t : ℕ) := ((Finset.range t).filter paid).card
  have mono (t : ℕ) : f (t+1) ≤ f (t+1+1) := by
    apply weight_mono h 3 (by positivity : 2^(4*(p^(t+1+1)))+1 ≠ 0)
    simpa only [pow_mul,show (2:ℕ)^4=16 by decide] using
      binary_contains (m:=p^(t+1+1)) po.pow (pow_dvd_pow p (by omega : t+1≤t+1+1))
  have step (t : ℕ) (last : t+1+1≤e) (good : paid t) : f (t+1)+1 ≤ f (t+1+1) := by
    let b:=4*p^(t+1)
    have lower := Nat.pow_le_pow_right (by omega : 0<p) (show 1≤t+1 by omega)
    have bb : 6≤b := by dsimp [b]; simp only [pow_one] at lower; omega
    have final : 2^(b*p)+1 ∣ M := by
      have db := (binary_contains hm ((pow_dvd_pow p last).trans ppe)).trans contains
      simpa only [b,pow_succ,Nat.mul_assoc,pow_mul 2 4,show (2:ℕ)^4=16 by decide] using db
    have H := step_composite h hM below simple bb good po hp final
    simpa only [f,b,pow_succ,Nat.mul_assoc] using H
  have grow (t : ℕ) (last : t+1 ≤ e) : f 1 + charges t ≤ f (t+1) := by
    induction t with
    | zero => simp [charges]
    | succ t ih =>
      have old := ih (by omega)
      by_cases yes : paid t
      · have inc := step t last yes
        have more : charges (t+1) = charges t+1 := by
          simp [charges,Finset.range_add_one,Finset.filter_insert,yes]
        omega
      · have inc := mono t
        have same : charges (t+1) = charges t := by
          simp [charges,Finset.range_add_one,Finset.filter_insert,yes]
        omega
  have pred : e-1+1=e := by omega
  have bound := grow (e-1) pred.le
  rw [pred] at bound
  change f 1 + compositeSteps p e ≤ f e at bound
  have eq (k : ℕ) (ok : Odd k) : W 3 (2^(4*k)+1) = W 3 17 + W 3 (quotient k) := by
    rw [←seed_eq ok,h.mult _ _ _ (by decide) (quotient_pos ok).ne']
  simp only [f,pow_one,eq p po,eq (p^e) po.pow] at bound
  omega

/-- Distinct prime-power towers contribute disjointly. Each tower earns its
first layer and every subsequent step with composite predecessor plus one. -/
theorem all_composite_successors {W} (h : Rules W) {m M : ℕ} (hm : Odd m) (hM : 0<M)
    (contains : 2^(4*m)+1 ∣ M) (below : mass W M < 2*M)
    (simple : ∀ p, p.Prime → 5 ≤ p → W p M ≤ 1) :
    (∑ p ∈ m.primeFactors, (1 + compositeSteps p (m.factorization p))) + 2 ≤ W 3 (2^(4*m)+1) := by
  apply sum_family h hm hM contains simple
  intro p hp
  have pr:=Nat.prime_of_mem_primeFactors hp
  have dv:=Nat.dvd_of_mem_primeFactors hp
  have po : Odd p := by obtain ⟨t,ht⟩:=dv; exact (Nat.odd_mul.mp (ht ▸ hm)).1
  have eq:=seed_eq po
  have sub : quotient p ∣ M := (show quotient p ∣ 2^(4*p)+1 by rw [←eq]; exact dvd_mul_left _ _).trans
    ((show 2^(4*p)+1 ∣ 2^(4*m)+1 by simpa only [pow_mul,show (2:ℕ)^4=16 by decide] using binary_contains hm dv).trans contains)
  have p3 : 3≤p := by have := pr.two_le; obtain ⟨t,ht⟩:=po; omega
  have first:=no_flat_at_four h hM sub p3 eq below simple
  have each:=count_composites h hm hM contains below simple pr.two_le po
    (Nat.ordProj_dvd m p) (pr.factorization_pos_of_dvd hm.pos.ne' dv)
  omega

end FixedThreePrimeLayers
#print axioms FixedThreePrimeLayers.all_composite_successors

namespace OneCharge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def b13 : ℚ := (14/13)*(104/102)
def b7 : ℚ := (8/7)*b13
def b5 : ℚ := 4/3
def b11 : ℚ := 8/7
def b3 (missingFive : Bool) : ℚ := (4/3)*(if missingFive then b11 else b5)
def w (b : Bool) (q : ℕ) : ℚ :=
  if q=3 then b3 b else if q=5 then b5 else if q=7 then (if b then b7 else 1) else
  if q=11 then b11 else if q=13 then b13 else NoFlat.bound q

def allowed (b : Bool) (q : ℕ) := if b then q≠5 else q≠7

theorem bound {p : ℕ} (b : Bool) (hp : p.Prime) (keep : allowed b p) :
    1+1/(p:ℚ) ≤ w b p ∧ w b p ≤ NoFlat.bound p := by
  by_cases e3 : p=3
  · subst p; cases b <;> decide +kernel
  by_cases e5 : p=5
  · subst p; cases b <;> decide +kernel
  by_cases e7 : p=7
  · subst p; cases b
    · exact (keep rfl).elim
    · decide +kernel
  by_cases e11 : p=11
  · subst p; cases b <;> decide +kernel
  by_cases e13 : p=13
  · subst p; cases b <;> decide +kernel
  simpa [w,e3,e5,e7,e11,e13,NoFlat.bound] using one_add_le_B hp.two_le

private theorem donor {c p b : ℕ} {E : ℕ → Prop} (hc : 0<c) (hp : p.Prime) (hd : c∣p+1)
    (cert : ∀ j : Fin (b/c+2), (c*j.val-1).Prime → E (c*j.val-1) ∨ b≤c*j.val-1) : E p ∨ b≤p := by
  by_cases high : b≤p
  · exact Or.inr high
  obtain ⟨j,hj⟩ := hd
  have jd : j≤b/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm,←hj]; omega)
  have eq : c*j-1=p := by omega
  simpa only [eq] using cert ⟨j,by omega⟩ (eq ▸ hp)

theorem transfer {p c : ℕ} (b : Bool) (pp : p.Prime) (odd : p≠2) (ap : allowed b p)
    (ac : allowed b c) (dv : c∣p+1) (sp : w b c ≠ NoFlat.bound c) :
    (1+1/(c:ℚ))*w b p ≤ w b c := by
  have general {a : ℕ} (ha : 2≤a) (le : a≤p) : w b p ≤ NoFlat.bound a :=
    (bound b pp ap).2.trans (B_anti ha le)
  have mul (a : ℕ) (v : ℚ) (h : w b p ≤ v) : (1+1/(a:ℚ))*w b p ≤ (1+1/(a:ℚ))*v :=
    mul_le_mul_of_nonneg_left h (by positivity)
  by_cases e : c=3
  · subst c
    have any := donor (E:=fun q=>q=2 ∨ q=5 ∨ q=11) (b:=17) (by decide : 0<3) pp dv (by decide +kernel)
    rcases any with ⟨h|h|h⟩|h
    · exact (odd h).elim
    · subst p; cases b
      · decide +kernel
      · exact (ap rfl).elim
    · subst p; cases b <;> decide +kernel
    · exact (mul 3 _ (general (by decide : 2≤17) h)).trans (by cases b <;> decide +kernel)
  by_cases f : c=5
  · subst c
    have any := donor (E:=fun _=>False) (b:=19) (by decide : 0<5) pp dv (by decide +kernel)
    exact (mul 5 _ (general (by decide : 2≤19) (any.resolve_left id))).trans (by cases b <;> decide +kernel)
  by_cases g : c=7
  · subst c
    have yes : b=true := by cases b <;> simp_all [allowed]
    have any := donor (E:=fun q=>q=13) (b:=41) (by decide : 0<7) pp dv (by decide +kernel)
    rcases any with t|t
    · subst p; rw [yes]; decide +kernel
    · exact (mul 7 _ (general (by decide : 2≤41) t)).trans (by rw [yes]; decide +kernel)
  by_cases i : c=11
  · subst c
    have any := donor (E:=fun _=>False) (b:=43) (by decide : 0<11) pp dv (by decide +kernel)
    exact (mul 11 _ (general (by decide : 2≤43) (any.resolve_left id))).trans (by cases b <;> decide +kernel)
  by_cases j : c=13
  · subst c
    have any := donor (E:=fun _=>False) (b:=103) (by decide : 0<13) pp dv (by decide +kernel)
    exact (mul 13 _ (general (by decide : 2≤103) (any.resolve_left id))).trans (by cases b <;> decide +kernel)
  exact False.elim (sp (by simp [w,e,f,g,i,j]))

theorem require_both {G Y Z : ℕ} {P : Finset ℕ} (big : 256≤Y) (floor : 2*Y≤Z)
    (fac : 17*G=16*Y+1) (pr : ∀q∈P, q.Prime ∧ q≠2) (pwr : ∃k:ℕ,Z=2^k)
    (balance : G*(∏q∈P,(q+1))=Z*(∏q∈P,q)) : 5∈P ∧ 7∈P := by
  classical
  have only2 (q : ℕ) (pq:q.Prime) (d:q∣Z) : q∈({2}:Finset ℕ) := by
    obtain ⟨v,hv⟩:=pwr
    rw [hv] at d
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d))
  have twice : (2^0+1)*G*(∏p∈P,(p+1))=2^(0+1)*Z*(∏p∈P,p) := by
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) balance
  have zp : 0<Z := by omega
  have gp : 0<G := by omega
  have impossible (b : Bool) (keep : ∀q∈P, allowed b q) : False := by
    obtain ⟨L,sub,leaf,low⟩ := master_gen (m:=0) pr only2 zp twice (w b)
      (fun q hq => bound b (pr q hq).1 (keep q hq))
      (fun p hp c hc d _ special => transfer b (pr p hp).1 (pr p hp).2 (keep p hp) (keep c hc) d special)
    have mers (q : ℕ) (hq : q∈L) : ∃k,q+1=2^k := by
      refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q) ?_⟩
      intro p hp hd
      by_contra no
      exact no (mem_singleton.mp (leaf q hq p hp no hd))
    have lim := SmoothMersenne.mersenne_bound (w b) L (fun q hq => (pr q (sub hq)).1) mers
      (fun q hq => ⟨lt_of_lt_of_le (by positivity : (0:ℚ)<1+1/(q:ℚ)) (bound b (pr q (sub hq)).1 (keep q (sub hq))).1,
        (bound b (pr q (sub hq)).1 (keep q (sub hq))).2⟩) (by cases b <;> decide +kernel)
    have cap : (∏q∈L,w b q)<21/10 := lim.trans_lt (by cases b <;> decide +kernel)
    have rhs : 1≤((G:ℚ)/Z)*(∏q∈L,w b q) := by norm_num at low; linarith only [low]
    have gt := rhs.trans_lt (mul_lt_mul_of_pos_left cap (by positivity : (0:ℚ)<(G:ℚ)/Z))
    have eq : (17:ℚ)*G=16*Y+1 := by exact_mod_cast fac
    have zz : (2:ℚ)*Y≤Z := by exact_mod_cast floor
    have yy : (256:ℚ)≤Y := by exact_mod_cast big
    field_simp at gt
    linarith
  constructor
  · by_contra no
    exact impossible true (fun q hq e => no (e ▸ hq))
  · by_contra no
    exact impossible false (fun q hq e => no (e ▸ hq))

end OneCharge

namespace FixedThreeForest
open Finset

/-- When the quotient past 17 uses a single ternary occurrence, its
expansion must contain both 5 and 7. Each is a separate capacity-one mark. -/
theorem one_charge_marks {W} (h : Rules W) {m u g : ℕ} (hm : 0 < m) (hg : g ∣ m)
    (hu : 3≤u) (fac : 17*g=2^(4*u)+1)
    (simple : ∀p,p.Prime → 5≤p → W p m≤1) (charge : W 3 g=1) :
    1≤W 5 g ∧ 1≤W 7 g := by
  classical
  have gp : 0<g := by
    by_contra! z
    have gz : g=0 := by omega
    simp [gz] at fac
  let k := 4*(u-1)
  let Y := 2^k
  let t := W 2 g
  let Z := 2^(t+2)
  have ky : 8≤k := by dsimp [k]; omega
  have big : 256≤Y := Nat.pow_le_pow_right (by decide : 0<2) ky
  have eqn : 17*g=16*Y+1 := by
    change 17*g=2^4*2^k+1
    rw [←pow_add, show 4+k=4*u by dsimp [k]; omega]
    exact fac
  have ge := mass_ge h gp
  have lower : g≤2^t*3 := by simpa [mass,t,charge] using ge
  have close : k ≤ t+1 := by
    by_contra! no
    have greater : 4*2^t ≤ Y := by
      have v := Nat.pow_le_pow_right (by decide : 0<2) (show t+2≤k by omega)
      simpa only [pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_comm] using v
    omega
  have floor : 2*Y≤Z := by
    have v := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤t+2 by omega)
    dsimp only [Y,Z]
    simpa only [pow_succ,Nat.mul_comm] using v
  obtain ⟨L,info,cnt,bal⟩ := occurrence_list h g gp
  have nd : L.Nodup := List.nodup_iff_count_le_one.mpr (fun p => by
    by_cases mem : p∈L
    · obtain ⟨pr,low⟩ := info p mem
      rw [cnt p pr low]
      exact (weight_mono h p hm.ne' hg).trans (simple p pr low)
    · simp [List.count_eq_zero_of_not_mem mem])
  let P := insert 3 L.toFinset
  have off : 3∉L.toFinset := by
    intro bad
    have := (info 3 (List.mem_toFinset.mp bad)).2
    omega
  have eq : g*(∏q∈P,(q+1))=Z*(∏q∈P,q) := by
    dsimp only [P]
    rw [prod_insert off,prod_insert off,List.prod_toFinset _ nd,List.prod_toFinset _ nd]
    have idprod : (L.map (fun x => x)).prod=L.prod := by simp
    rw [idprod]
    dsimp only [Z]
    rw [charge,pow_one] at bal
    change g*(4*(L.map (·+1)).prod)=2^(t+2)*(3*L.prod)
    rw [pow_add]
    change g*(4*(L.map (·+1)).prod)=(2^t*4)*(3*L.prod)
    change g*(L.map (·+1)).prod=2^t*3*L.prod at bal
    linear_combination 4*bal
  have pr (q : ℕ) (hq : q∈P) : q.Prime ∧ q≠2 := by
    rcases mem_insert.mp hq with rfl|eq
    · decide
    · obtain ⟨pq,h5⟩ := info q (List.mem_toFinset.mp eq)
      exact ⟨pq,by omega⟩
  have pair := OneCharge.require_both big floor eqn pr ⟨t+2,rfl⟩ eq
  have mark {q : ℕ} (ne : q≠3) (hq : q∈P) : 1≤W q g := by
    have mem := List.mem_toFinset.mp ((mem_insert.mp hq).resolve_left ne)
    obtain ⟨pq,h5⟩ := info q mem
    exact (cnt q pq h5) ▸ List.count_pos_iff.mpr mem
  exact ⟨mark (by decide) pair.1,mark (by decide) pair.2⟩
end FixedThreeForest

#print axioms FixedThreeForest.one_charge_marks
namespace FixedThreePrimeLayers
open FixedThreeForest Finset

/-- At most one first prime-index layer can consume just one ternary mark.
Every remaining first layer consumes at least two, and composite successor
exponents continue to contribute independently further up each prime tower. -/
theorem double_distinct_and_composites {W} (h : Rules W) {m M : ℕ}
    (hm : Odd m) (hM : 0<M) (contains : 2^(4*m)+1 ∣ M)
    (below : mass W M<2*M) (simple : ∀p,p.Prime → 5≤p → W p M≤1) :
    2*m.primeFactors.card + 1 + ∑p∈m.primeFactors, compositeSteps p (m.factorization p) ≤ W 3 (2^(4*m)+1) := by
  classical
  let A := 2^(4*m)+1
  let cost (p : ℕ) := W 3 (quotient p)
  let K := m.primeFactors
  let weak := K.filter (fun p => cost p=1)
  have pos : 0<A := by dsimp [A]; positivity
  have cap (q : ℕ) (pr : q.Prime) (low : 5≤q) : W q A ≤ 1 :=
    (weight_mono h q hM.ne' contains).trans (simple q pr low)
  have self : 1≤W 17 17 := by rw [h.shift 17 17 (by decide) (by decide)]; simp
  have single := no_square_seventeen pos.ne' (W 17) (h.mult 17) self (cap 17 (by decide) (by decide))
  have info (p : ℕ) (hp : p∈K) : Odd p ∧ 3≤p ∧ quotient p∣M := by
    have pr:=Nat.prime_of_mem_primeFactors hp
    have dv:=Nat.dvd_of_mem_primeFactors hp
    have po : Odd p := by obtain ⟨t,ht⟩:=dv; exact (Nat.odd_mul.mp (ht ▸ hm)).1
    have eq:=seed_eq po
    have sub : quotient p ∣ M := (show quotient p ∣ 2^(4*p)+1 by rw [←eq]; exact dvd_mul_left _ _).trans
      ((show 2^(4*p)+1 ∣ 2^(4*m)+1 by simpa only [pow_mul,show (2:ℕ)^4=16 by decide] using binary_contains hm dv).trans contains)
    exact ⟨po,by have := pr.two_le; obtain ⟨i,e⟩ := po; omega,sub⟩
  have wle : weak.card≤1 := card_le_one.mpr (by
    intro p hp q hq
    obtain ⟨pK,p1⟩ := mem_filter.mp hp
    obtain ⟨qK,q1⟩ := mem_filter.mp hq
    have mark (i : ℕ) (mem : i∈K) (low : cost i=1) : 1≤W 7 (quotient i) := by
      obtain ⟨odd,lb,sub⟩ := info i mem
      exact (one_charge_marks h hM sub lb (seed_eq odd) simple low).2
    exact unique_mark hm (Nat.prime_of_mem_primeFactors pK) (Nat.prime_of_mem_primeFactors qK)
      (Nat.dvd_of_mem_primeFactors pK) (Nat.dvd_of_mem_primeFactors qK) single (W 7) (h.mult 7)
      (cap 7 (by decide) (by decide)) (mark p pK p1) (mark q qK q1))
  have point (p : ℕ) (hp : p∈K) : 2≤cost p + if cost p=1 then 1 else 0 := by
    obtain ⟨odd,lb,sub⟩ := info p hp
    have first : 1≤cost p := no_flat_at_four h hM sub lb (seed_eq odd) below simple
    split <;> omega
  have costs := sum_le_sum point
  rw [sum_add_distrib, sum_boole, sum_const, smul_eq_mul] at costs
  change K.card*2 ≤ (∑p∈K,cost p) + weak.card at costs
  have budget := sum_family (cost:=fun p=>cost p+compositeSteps p (m.factorization p)) h hm hM contains simple (by
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    exact count_composites h hm hM contains below simple pr.two_le (info p hp).1
      (Nat.ordProj_dvd m p) (pr.factorization_pos_of_dvd hm.pos.ne' (Nat.dvd_of_mem_primeFactors hp)))
  rw [sum_add_distrib] at budget
  change (∑p∈K,cost p) + (∑p∈K, compositeSteps p (m.factorization p)) + 2 ≤ W 3 A at budget
  change 2*K.card + 1 + (∑p∈K, compositeSteps p (m.factorization p)) ≤ W 3 A
  omega

end FixedThreePrimeLayers
#print axioms FixedThreePrimeLayers.double_distinct_and_composites

namespace FixedThreePrimeLayers
open FixedThreeForest Finset

/-- When a second seed has already consumed the occurrence of 5 or 7, each
first prime-index layer costs at least two ternary occurrences. -/
theorem double_with_occupied_mark {W} (h : Rules W) {m M : ℕ}
    (hm : Odd m) (hM : 0<M) (contains : 2^(4*m)+1 ∣ M) (below : mass W M<2*M)
    (simple : ∀p,p.Prime → 5≤p → W p M≤1) (occupied : W 5 (2^(4*m)+1)=0 ∨ W 7 (2^(4*m)+1)=0) :
    (∑ p∈m.primeFactors, (2 + compositeSteps p (m.factorization p))) + 2 ≤ W 3 (2^(4*m)+1) := by
  apply sum_family h hm hM contains simple
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have dv := Nat.dvd_of_mem_primeFactors hp
  have po : Odd p := by obtain ⟨t,ht⟩ := dv; exact (Nat.odd_mul.mp (ht ▸ hm)).1
  have p3 : 3≤p := by have := pr.two_le; obtain ⟨k,he⟩ := po; omega
  have eq := seed_eq po
  have div : quotient p ∣ 2^(4*m)+1 := (show quotient p ∣ 2^(4*p)+1 by rw [←eq]; exact dvd_mul_left _ _).trans
    (by simpa only [pow_mul,show (2:ℕ)^4=16 by decide] using binary_contains hm dv)
  have sub := div.trans contains
  have first := no_flat_at_four h hM sub p3 eq below simple
  have extra : W 3 (quotient p)≠1 := by
    intro low
    obtain ⟨five,seven⟩ := one_charge_marks h hM sub p3 eq simple low
    rcases occupied with hf|hs
    · have := weight_mono h 5 (by positivity : 2^(4*m)+1≠0) div
      omega
    · have := weight_mono h 7 (by positivity : 2^(4*m)+1≠0) div
      omega
  have further := count_composites h hm hM contains below simple pr.two_le po
    (Nat.ordProj_dvd m p) (pr.factorization_pos_of_dvd hm.pos.ne' dv)
  omega

theorem ternary_seed_mark {W} (h : Rules W) {e : ℕ} (modulus : e%4=2 ∨ e%8=4) :
    1≤W 5 (3^e+1) ∨ 1≤W 7 (3^e+1) := by
  have tower (k t : ℕ) (odd : Odd t) : 3^k+1 ∣ 3^(k*t)+1 := by
    simpa only [pow_mul,one_pow] using odd.nat_add_dvd_pow_add_pow (3^k) 1
  have self (q : ℕ) (pr : q.Prime) (q5 : 5≤q) : 1≤W q q := by
    rw [h.shift _ _ pr q5]; simp
  rcases modulus with two|four
  · left
    have dv := tower 2 (e/2) (Nat.odd_iff.mpr (by omega))
    rw [show 2*(e/2)=e by omega] at dv
    exact (self 5 (by decide) (by decide)).trans (weight_mono h 5 (by positivity : 3^e+1≠0)
      ((by decide : 5∣3^2+1).trans dv))
  · right
    have dv := tower 4 (e/4) (Nat.odd_iff.mpr (by omega))
    rw [show 4*(e/4)=e by omega] at dv
    have in41 : 1≤W 7 41 := by
      have bound := (self 7 (by decide) (by decide)).trans (weight_mono h 7 (by decide : 42≠0) (by decide : 7∣42))
      rw [h.shift 7 41 (by decide) (by decide)]
      exact bound
    exact in41.trans (weight_mono h 7 (by positivity : 3^e+1≠0) ((by decide : 41∣3^4+1).trans dv))

/-- Fixed-e corollary for both classes, including e = 764. -/
theorem fixed_even_exponent {W} (h : Rules W) {m e : ℕ} (hm : Odd m) (modulus : e%4=2 ∨ e%8=4)
    (twos : W 2 (2^(4*m)+1)+W 2 (3^e+1)=4*m+1) (threes : W 3 (2^(4*m)+1)+W 3 (3^e+1)=e)
    (simple : ∀p,p.Prime → 5≤p → W p (2^(4*m)+1)+W p (3^e+1)≤1) :
    (∑ p∈m.primeFactors, (2 + compositeSteps p (m.factorization p))) + 2 + W 3 (3^e+1) ≤ e := by
  let A := 2^(4*m)+1
  let B := 3^e+1
  let M := A*B
  have ap : A≠0 := by dsimp [A]; positivity
  have bp : B≠0 := by dsimp [B]; positivity
  have ms : ∀p,p.Prime → 5≤p → W p M≤1 := by
    intro p pr low
    exact (h.mult p A B ap bp).trans_le (simple p pr low)
  have below : mass W M<2*M := by
    change 2^(W 2 (A*B))*3^(W 3 (A*B)) < 2*(A*B)
    rw [h.mult 2 A B ap bp,h.mult 3 A B ap bp]
    dsimp only [A,B]
    rw [twos,threes,pow_succ]
    nlinarith only [show 0<2^(4*m) by positivity, show 0<3^e by positivity]
  have occupied : W 5 A=0 ∨ W 7 A=0 := by
    rcases ternary_seed_mark h modulus with five|seven
    · left
      have b := simple 5 (by decide) (by decide)
      dsimp only [A]
      omega
    · right
      have b := simple 7 (by decide) (by decide)
      dsimp only [A]
      omega
  have out := double_with_occupied_mark h hm (show 0<M by dsimp [M,A,B]; positivity)
    (show 2^(4*m)+1∣M from dvd_mul_right _ _) below ms occupied
  omega

end FixedThreePrimeLayers
#print axioms FixedThreePrimeLayers.fixed_even_exponent

namespace FixedThreePrimeLayers
open FixedThreeForest

theorem weighted_multiplicity {W} (h : Rules W) {m M : ℕ} (hm : Odd m) (hM : 0 < M)
    (off : ¬5∣m) (contains : 2^(4*m)+1 ∣ M) (below : mass W M < 2*M)
    (simple : ∀ p, p.Prime → 5 ≤ p → W p M ≤ 1) :
    (∑ p∈m.primeFactors, (1+(m.factorization p-1)/residuePeriod p)) + 2 ≤ W 3 (2^(4*m)+1) := by
  have base := multiplicities_at_all_odd_indices h hm hM contains below simple
  have convert (p : ℕ) (hp : p∈m.primeFactors) :
      (if p=5 then 1+m.factorization p/2 else m.factorization p ⌈/⌉ orderOf (p:ZMod 5))
        = 1+(m.factorization p-1)/residuePeriod p := by
    have nd : ¬5∣p := fun d=>off (d.trans (Nat.dvd_of_mem_primeFactors hp))
    have ne : p≠5 := by
      rintro rfl
      exact nd (dvd_refl 5)
    have pe := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm.pos.ne' (Nat.dvd_of_mem_primeFactors hp)
    rw [if_neg ne, ←residuePeriod_eq_order nd, Nat.ceilDiv_eq_add_pred_div,
      show m.factorization p+residuePeriod p-1=(m.factorization p-1)+residuePeriod p by omega,
      Nat.add_div_right _ (period_positive p), Nat.add_comm]
  rwa [Finset.sum_congr rfl convert] at base

theorem multiplicities_by_order {W} (h : Rules W) {m M : ℕ} (hm : Odd m) (hM : 0 < M)
    (off : ¬5∣m) (contains : 2^(4*m)+1 ∣ M) (below : mass W M < 2*M)
    (simple : ∀ p, p.Prime → 5 ≤ p → W p M ≤ 1) :
    (∑ p∈m.primeFactors, m.factorization p ⌈/⌉ orderOf (p : ZMod 5)) + 2 ≤ W 3 (2^(4*m)+1) := by
  have H := weighted_multiplicity h hm hM off contains below simple
  have eq (p : ℕ) (hp : p ∈ m.primeFactors) :
      m.factorization p ⌈/⌉ orderOf (p : ZMod 5) = 1 + (m.factorization p-1)/residuePeriod p := by
    have pe := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm.pos.ne' (Nat.dvd_of_mem_primeFactors hp)
    rw [←residuePeriod_eq_order (fun h => off (h.trans (Nat.dvd_of_mem_primeFactors hp))),Nat.ceilDiv_eq_add_pred_div,
      show m.factorization p + residuePeriod p - 1 = (m.factorization p-1) + residuePeriod p by omega,
      Nat.add_div_right _ (period_positive p),Nat.add_comm]
  rw [Finset.sum_congr rfl eq]
  exact H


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
    m.primeFactors.card+2 ≤ W 3 (2^(4*m)+1) := by
  have full := all_composite_successors h hm hM contains below simple
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at full
  omega

end FixedThreePrimeLayers
