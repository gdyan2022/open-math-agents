import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2
import Mathlib


/-!
For an odd m passing every finite marking test at that index in the exponent-764 branch,
m has at most 38 prime factors with multiplicity and at most 19 distinct prime factors.
Each exponent is at most 28, or 19 for a prime that is 1 modulo 3. These bounds also
apply to an actual unitary perfect number with binary valuation 8m and sole repeated
odd prime 3 of exponent 764. Primes with 2,3-smooth successor up to one million are
enumerated and charged globally, with 7 and 11 already occupied by the roots.
For actual unitary perfect n, @etgbrown (7030b0ee51; shorter proof 8c137632e7)
already excluded every prime divisor of m at most 127 under the hypotheses of that branch.
The remaining question is the size of larger individual prime divisors of m.
The goal with exponent eight was posed by @Pixelstorm44 (#55485), who determined the combined ternary weight 761.
@justusklocke-cloud proved Ω(m) ≤ 760 for actual unitary perfect numbers by charging odd-numbered
layers (#66137), and separately excluded a whole infinite tower of fitting indices (#67432,
with marking work by @wtho704). The weaker finite-index hypothesis below requires all finitely
supported marking tests at only that index. The stronger composite-successor criterion covers
odd predecessor positions such as j=3 modulo 6, even when p is 2 modulo 3. It yields
v_p(m) ≤ 570, or 380 for p=1 modulo 3, and an aggregate residue correction.
The forest occurrence identity is from our fixed-three work (#66130, #66161), using the
Mersenne transfer argument of @drdedge (#47497), @adammcarter's master bound (#1834)
and his isolated Mersenne tail (8057b6fc489). @hkvst gave the occurrence-weight accounting
identity for an actual unitary perfect number. The fixed factor 41 also appears in 400f44b3127.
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
def bound (q : ℕ) : ℚ := ((q:ℚ)+1)/((q:ℚ)-1)
end NoFlat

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


end OneCharge

namespace OddSeed
open Finset

def layer (D u : ℕ) := (D^u+1)/(D+1)

theorem layer_eq (D : ℕ) {u : ℕ} (hu : Odd u) : (D+1)*layer D u = D^u+1 := by
  apply Nat.mul_div_cancel'
  simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow D 1

theorem layer_pos (D : ℕ) {u : ℕ} (hu : Odd u) : 0<layer D u := by
  by_contra! h
  have eq := layer_eq D hu
  rw [show layer D u=0 by omega,mul_zero] at eq
  omega

theorem layer_dvd (D : ℕ) {u m : ℕ} (hm : Odd m) (du : u∣m) : layer D u ∣ layer D m := by
  obtain ⟨t,ht⟩ := du
  have od := Nat.odd_mul.mp (ht ▸ hm)
  have dvd : D^u+1 ∣ D^m+1 := by
    rw [ht,pow_mul]
    simpa only [one_pow] using od.2.nat_add_dvd_pow_add_pow (D^u) 1
  rw [←layer_eq D od.1,←layer_eq D hm] at dvd
  exact Nat.dvd_of_mul_dvd_mul_left (by omega) dvd

/-- Two odd coprime indices give coprime quotients, even when a prime
dividing the common base factor divides an index. -/
theorem coprime_layers (D : ℕ) {u v : ℕ} (hu : Odd u) (hv : Odd v) (cop : u.Coprime v) :
    (layer D u).Coprime (layer D v) := by
  let g := Nat.gcd (D^u+1) (D^v+1)
  have per {j : ℕ} (odd : Odd j) (dv : g∣D^j+1) : orderOf (-(D:ZMod g)) ∣ j := by
    have eq := (ZMod.natCast_eq_zero_iff (D^j+1) g).mpr dv
    push_cast at eq
    apply orderOf_dvd_of_pow_eq_one
    rw [odd.neg_pow]
    linear_combination -eq
  have ord := Nat.eq_one_of_dvd_coprimes cop (per hu (Nat.gcd_dvd_left _ _)) (per hv (Nat.gcd_dvd_right _ _))
  have root := orderOf_eq_one_iff.mp ord
  have zero : ((D+1:ℕ):ZMod g)=0 := by push_cast; linear_combination -root
  have divides := (ZMod.natCast_eq_zero_iff (D+1) g).mp zero
  change Nat.gcd (D^u+1) (D^v+1) ∣ D+1 at divides
  rw [←layer_eq D hu,←layer_eq D hv,Nat.gcd_mul_left] at divides
  have one : Nat.gcd (layer D u) (layer D v) ∣ 1 := Nat.dvd_of_mul_dvd_mul_left (by omega : 0<D+1) (by simpa using divides)
  exact Nat.eq_one_of_dvd_one one

theorem all_layers (D : ℕ) {m : ℕ} (hm : Odd m) :
    (∏p∈m.primeFactors,layer D p) ∣ layer D m := by
  have aux (S : Finset ℕ) (sub : S⊆m.primeFactors) : (∏p∈S,layer D p) ∣ layer D m := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert p S off ih =>
      have pM := sub (mem_insert_self p S)
      have dp := Nat.dvd_of_mem_primeFactors pM
      have po : Odd p := by obtain ⟨k,eq⟩:=dp; exact (Nat.odd_mul.mp (eq ▸ hm)).1
      have rest (q : ℕ) (hq : q∈S) := sub (mem_insert_of_mem hq)
      rw [prod_insert off]
      have cop : (layer D p).Coprime (∏q∈S,layer D q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        have qM := rest q hq
        have qo : Odd q := by obtain ⟨k,eq⟩:=Nat.dvd_of_mem_primeFactors qM; exact (Nat.odd_mul.mp (eq ▸ hm)).1
        exact coprime_layers D po qo ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors pM) (Nat.prime_of_mem_primeFactors qM)).mpr (fun eq=>off (eq ▸ hq)))
      exact cop.mul_dvd_of_dvd_of_dvd (layer_dvd D hm dp) (ih fun q hq=>rest q hq)
  exact aux _ (fun _ h=>h)
end OddSeed


namespace OneCharge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- A simple prime forest with pure binary target and ratio at least two
must include 7. The seed size does not enter this estimate. -/
theorem seven_of_double {G Z : ℕ} {P : Finset ℕ} (gp : 0<G) (floor : 2*G≤Z)
    (pr : ∀q∈P, q.Prime ∧ q≠2) (pwr : ∃k:ℕ,Z=2^k)
    (balance : G*(∏q∈P,(q+1))=Z*(∏q∈P,q)) : 7∈P := by
  classical
  have only2 (q : ℕ) (pq:q.Prime) (d:q∣Z) : q∈({2}:Finset ℕ) := by
    obtain ⟨v,hv⟩:=pwr
    rw [hv] at d
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow d))
  have twice : (2^0+1)*G*(∏p∈P,(p+1))=2^(0+1)*Z*(∏p∈P,p) := by
    simpa [mul_assoc] using congrArg (fun t : ℕ=>2*t) balance
  have zp : 0<Z := by omega
  have impossible (b : Bool) (keep : ∀q∈P, allowed b q) (cert : w b 3*w b 7*w b 31*w b 127*((8192/8190)*(32768/32767)) < 2) : False := by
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
    have cap : (∏q∈L,w b q)<2 := lim.trans_lt cert
    have rhs : 1≤((G:ℚ)/Z)*(∏q∈L,w b q) := by norm_num at low; linarith only [low]
    have gt := rhs.trans_lt (mul_lt_mul_of_pos_left cap (by positivity : (0:ℚ)<(G:ℚ)/Z))
    have zz : (2:ℚ)*G≤Z := by exact_mod_cast floor
    field_simp at gt
    linarith
  by_contra no
  exact impossible false (fun q hq e=>no (e ▸ hq)) (by decide +kernel)
end OneCharge


namespace FixedThreeForest
open Finset
theorem one_seven_general {W} (h : Rules W) {m d k g : ℕ} (hm : 0 < m) (hg : g ∣ m)
    (d2 : 2≤d) (eqn : (2^d+1)*g=2^d*2^k+1)
    (simple : ∀p,p.Prime → 5≤p → W p m≤1) (charge : W 3 g=1) : 1≤W 7 g := by
  classical
  have gp : 0<g := by
    by_contra! z
    have gz : g=0 := by omega
    simp [gz] at eqn
  let Y := 2^k
  let t := W 2 g
  let Z := 2^(t+2)
  have d4 : 4≤2^d := Nat.pow_le_pow_right (by decide : 0<2) d2
  have Yp : 0<Y := by dsimp [Y]; positivity
  have rel : (2^d+1)*g=2^d*Y+1 := eqn
  have gy : g≤Y := by
    by_contra! no
    have t := Nat.mul_le_mul_left (2^d+1) (show Y+1≤g by omega)
    nlinarith only [rel,t,d4,Yp]
  have ge := mass_ge h gp
  have lower : g≤2^t*3 := by simpa [mass,t,charge] using ge
  have close : k ≤ t+1 := by
    by_contra! no
    have greater : 4*2^t ≤ Y := by
      have v := Nat.pow_le_pow_right (by decide : 0<2) (show t+2≤k by omega)
      simpa only [pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_comm] using v
    have v := Nat.mul_le_mul_left (2^d) greater
    have bound := Nat.mul_le_mul_left (2^d+1) lower
    have spare := Nat.mul_le_mul_right (2^t) d4
    nlinarith only [v,bound,rel,spare,show 0<2^t by positivity]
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
  have seven := OneCharge.seven_of_double gp ((Nat.mul_le_mul_left 2 gy).trans floor) pr ⟨t+2,rfl⟩ eq
  have mem : 7∈L := List.mem_toFinset.mp ((mem_insert.mp seven).resolve_left (by decide))
  exact (cnt 7 (by decide) (by decide)) ▸ (List.count_pos_iff.mpr mem)
end FixedThreeForest



namespace FiniteEight
open FixedThreeForest Finset OddSeed

/-- The scarce mark 7 by itself enforces the local dyadic deficiency on
every pure binary block. No upper bound on the global binary mass is needed. -/
theorem zero_endpoint {W} (h : Rules W) {d k g : ℕ} (hd : 3≤d) (dk : d≤k)
    (eqn : (2^d+1)*g=2^d*2^k+1) (simple : ∀p,p.Prime → 5≤p → W p g≤1)
    (no7 : W 7 g=0) (zero : W 3 g=0) : (d+1).Prime := by
  have gp : 0<g := by by_contra! z; simp [show g=0 by omega] at eqn
  obtain ⟨L,hL,cnt,bal⟩ := occurrence_list h g gp
  have nd : L.Nodup := List.nodup_iff_count_le_one.mpr (fun p => by
    by_cases hp : p∈L
    · obtain ⟨pr,p5⟩:=hL p hp
      rw [cnt p pr p5]
      exact simple p pr p5
    · simp [List.count_eq_zero_of_not_mem hp])
  let P := L.toFinset
  have pr (p : ℕ) (hp : p∈P) : p.Prime ∧ 3<p := by
    obtain ⟨pr,lb⟩:= hL p (List.mem_toFinset.mp hp)
    exact ⟨pr,by omega⟩
  have balance : g*(∏p∈P,(p+1))=2^(W 2 g)*(∏p∈P,p) := by
    dsimp only [P]
    rw [List.prod_toFinset _ nd, List.prod_toFinset _ nd]
    simpa [zero] using bal
  have upper : 2^(W 2 g)<2*g := by
    by_contra! far
    have mark := OneCharge.seven_of_double gp far (fun p hp => ⟨(pr p hp).1,by have := (pr p hp).2; omega⟩)
      ⟨_,rfl⟩ balance
    have count := List.count_pos_iff.mpr (List.mem_toFinset.mp mark)
    rw [cnt 7 (by decide) (by decide),no7] at count
    omega
  have lower := mass_ge h gp
  simp only [mass,zero,pow_zero,mul_one] at lower
  have pp : 1<2^d := one_lt_pow₀ (by decide) (by omega)
  have gy : g≤2^k := by nlinarith only [eqn,pp]
  have yg : 2^k<2*g := by nlinarith only [eqn,pp,gp]
  have same : W 2 g=k := by
    rcases lt_trichotomy (W 2 g) k with hl|eq|hl
    · have p := Nat.pow_le_pow_right (by decide : 0<2) (show W 2 g+1≤k by omega)
      rw [pow_succ] at p; omega
    · exact eq
    · have p := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤W 2 g by omega)
      rw [pow_succ] at p; omega
  rw [same] at balance
  have mark := MersenneLayer.necessary_endpoint hd (Nat.pow_le_pow_right (by decide) dk) eqn pr ⟨k,rfl⟩ balance
  exact Nat.Prime.of_mersenne (pr _ mark).1

theorem composite_cost {W} (h : Rules W) {d k g : ℕ} (hd : 3≤d) (dk : d≤k)
    (eqn : (2^d+1)*g=2^d*2^k+1) (simple : ∀p,p.Prime → 5≤p → W p g≤1)
    (no7 : W 7 g=0) (composite : ¬(d+1).Prime) : 2≤W 3 g := by
  have gp : 0<g := by by_contra! z; simp [show g=0 by omega] at eqn
  have zero : W 3 g≠0 := fun z=>composite (zero_endpoint h hd dk eqn simple no7 z)
  have one : W 3 g≠1 := by
    intro o
    have s := one_seven_general h gp (dvd_refl g) (by omega) eqn simple o
    omega
  omega

theorem not_three {W} (h : Rules W) {m : ℕ} (hm : Odd m) (no7 : W 7 (256^m+1)=0) : ¬3∣m := by
  intro bad
  have s := h.shift 7 7 (by decide) (by decide)
  have v := weight_mono h 7 (by decide : 98≠0) (by decide : 7∣98)
  have up := h.shift 7 97 (by decide) (by decide)
  obtain ⟨k,eq⟩ := bad
  have odd := (Nat.odd_mul.mp (eq ▸ hm)).2
  have sub : 256^3+1∣256^m+1 := by rw [eq,pow_mul]; simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (256^3) 1
  have low := weight_mono h 7 (by positivity : 256^m+1≠0) ((by decide : 97∣256^3+1).trans sub)
  norm_num at s up
  omega

end FiniteEight
#print axioms FiniteEight.composite_cost

namespace FiniteEight
open FixedThreeForest OddSeed Finset

def stages (p v : ℕ) := ((range v).filter (fun j => ¬(8*p^j+1).Prime)).card

/-- Every composite successor of a predecessor exponent costs two copies
of 3. These charges add along a single tower even without a mass bound. -/
theorem tower {W} (h : Rules W) {m p v : ℕ} (hm : Odd m) (po : Odd p) (p2 : 2≤p)
    (pv : p^v∣m) (simple : ∀b,b.Prime → 5≤b → W b (256^m+1)≤1)
    (no7 : W 7 (256^m+1)=0) :
    2*stages p v ≤ W 3 (layer 256 (p^v)) := by
  let a (j : ℕ) := 256^(p^j)+1
  have base (j : ℕ) : a j=2^(8*p^j)+1 := by simp only [a,pow_mul]; rfl
  have toMain {j : ℕ} (jv : j≤v) : a j∣256^m+1 := by
    obtain ⟨k,eq⟩ := (pow_dvd_pow p jv).trans pv
    have odd := (Nat.odd_mul.mp (eq ▸ hm)).2
    rw [eq,pow_mul]; simpa only [a,one_pow] using odd.nat_add_dvd_pow_add_pow (256^(p^j)) 1
  have grow (j : ℕ) (jv : j≤v) : W 3 257 + 2*stages p j ≤ W 3 (a j) := by
    induction j with
    | zero => simp [a,stages]
    | succ j ih =>
      let d:=8*p^j
      let g:=layer (2^d) p
      have eq : (2^d+1)*g=a (j+1) := by
        rw [base,pow_succ,←Nat.mul_assoc]
        change (2^d+1)*g=2^(d*p)+1
        rw [pow_mul 2 d p]
        exact layer_eq _ po
      have dp : 3≤d := by dsimp [d]; have := Nat.pow_pos (by omega : 0<p) (n:=j); omega
      have beta : d+d*(p-1)=d*p := by
        calc _ = d*(1+(p-1)) := by ring
             _ = d*p := by congr 1; omega
      have rel : (2^d+1)*g=2^d*2^(d*(p-1))+1 := by
        rw [←pow_add,beta,pow_mul 2 d p]; exact layer_eq _ po
      have dvd : g∣256^m+1 := (show g∣a (j+1) by rw [←eq]; exact dvd_mul_left _ _).trans (toMain jv)
      have gp := layer_pos (2^d) po
      have acc : W 3 (a j)+W 3 g=W 3 (a (j+1)) := by rw [←eq,base,h.mult _ _ _ (by positivity) gp.ne']
      have prev := ih (by omega)
      by_cases comp : ¬(8*p^j+1).Prime
      · have v := composite_cost h dp (by simpa using Nat.mul_le_mul_left d (show 1≤p-1 by omega)) rel
          (fun b bp bl => (weight_mono h b (by positivity : 256^m+1≠0) dvd).trans (simple b bp bl))
          (by have := weight_mono h 7 (by positivity : 256^m+1≠0) dvd; omega) comp
        have step : stages p (j+1)=stages p j+1 := by simp [stages,range_add_one,filter_insert,comp]
        omega
      · have step : stages p (j+1)=stages p j := by simp [stages,range_add_one,filter_insert,comp]
        omega
  have out := grow v le_rfl
  have eq := layer_eq 256 (po.pow (n:=v))
  have endw : W 3 (a v)=W 3 257 + W 3 (layer 256 (p^v)) := by
    change W 3 (256^(p^v)+1)=_
    rw [←eq,h.mult _ _ _ (by decide) (layer_pos 256 po.pow).ne']
  omega

/-- Odd prime-power towers with different base primes are coprime after
normalization, so a finite marking suffices to bound their total cost. -/
theorem all_towers {W} (h : Rules W) {m : ℕ} (hm : Odd m)
    (simple : ∀b,b.Prime → 5≤b → W b (256^m+1)≤1) (no7 : W 7 (256^m+1)=0) :
    W 3 257 + 2*(∑p∈m.primeFactors,stages p (m.factorization p)) ≤ W 3 (256^m+1) := by
  let K:=m.primeFactors
  let u (p : ℕ):=p^m.factorization p
  let f (p : ℕ):=layer 256 (u p)
  have odd (p : ℕ) (ip : p∈K) : Odd p := by
    obtain ⟨t,eq⟩:=Nat.dvd_of_mem_primeFactors ip
    exact (Nat.odd_mul.mp (eq ▸ hm)).1
  have pos (p : ℕ) (ip : p∈K) : 0<f p := layer_pos 256 (odd p ip).pow
  have aux (S : Finset ℕ) (sub : S⊆K) :
      (∏p∈S,f p)∣layer 256 m ∧ W 3 (∏p∈S,f p)=∑p∈S,W 3 (f p) := by
    induction S using Finset.induction_on with
    | empty => have eq:=h.mult 3 1 1 (by decide) (by decide); simp at eq ⊢; omega
    | insert p S off ih =>
      have ip := sub (mem_insert_self p S)
      have inc : S⊆K := fun q hq=>sub (mem_insert_of_mem hq)
      obtain ⟨dv,w⟩ := ih inc
      have cop : (f p).Coprime (∏q∈S,f q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q iq
        apply coprime_layers 256 (odd p ip).pow (odd q (inc iq)).pow
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ip) (Nat.prime_of_mem_primeFactors (inc iq))).mpr
          (fun eq=>off (eq ▸ iq))).pow _ _
      rw [prod_insert off,sum_insert off,h.mult 3 _ _ (pos p ip).ne' (prod_pos (fun q iq=>pos q (inc iq))).ne',w]
      exact ⟨cop.mul_dvd_of_dvd_of_dvd (layer_dvd 256 hm (Nat.ordProj_dvd m p)) dv,rfl⟩
  obtain ⟨sub,w⟩ := aux K (fun _ i=>i)
  have sum := sum_le_sum (fun p (ip:p∈K)=>tower h hm (odd p ip) (Nat.prime_of_mem_primeFactors ip).two_le
    (Nat.ordProj_dvd m p) simple no7)
  have b := weight_mono h 3 (layer_pos 256 hm).ne' sub
  rw [w] at b
  rw [←mul_sum] at sum
  rw [←layer_eq 256 hm,h.mult 3 _ _ (by decide) (layer_pos 256 hm).ne']
  exact Nat.add_le_add_left (sum.trans b) _

end FiniteEight
#print axioms FiniteEight.all_towers

namespace FiniteEight
open FixedThreeForest OddSeed Finset

/-- Positions 0, 2, 3, 4 modulo six always qualify when p is prime to 3.
If p is 1 modulo 3, every position qualifies. -/
theorem qualifies {p j : ℕ} (off : ¬3∣p) (hit : p%3=1 ∨ j%2=0 ∨ j%3=0) :
    ¬(8*p^j+1).Prime := by
  have pp : 0<p := by by_contra! h; exact off (by simp [show p=0 by omega])
  have pw := Nat.pow_pos pp (n:=j)
  have modpow (h : p%3=1 ∨ j%2=0) : p^j%3=1 := by
    rcases h with a|b
    · rw [Nat.pow_mod, a, one_pow]; decide
    · have sq : p^2%3=1 := by
        have nz : p%3≠0 := fun z=>off (Nat.dvd_of_mod_eq_zero z)
        have r : p%3=1 ∨ p%3=2 := by omega
        rcases r with r|r <;> rw [Nat.pow_mod,r]
      rw [show j=2*(j/2) by omega,pow_mul,Nat.pow_mod,sq,one_pow]; decide
  by_cases pair : p%3=1 ∨ j%2=0
  · have w := modpow pair
    apply Nat.not_prime_of_dvd_of_lt (m:=3) _ (by decide) (by omega)
    exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod,Nat.mul_mod,w])
  · have rem : j%3=0 := by tauto
    let x:=2*p^(j/3)
    have xp : 2≤x := by dsimp [x]; have := Nat.pow_pos pp (n:=j/3); omega
    have cube : 8*p^j+1=x^3+1 := by
      dsimp [x]
      rw [mul_pow,←pow_mul p,show j/3*3=j by omega]
      rfl
    rw [cube]
    have dv : x+1∣x^3+1 := by simpa only [one_pow] using (by decide : Odd 3).nat_add_dvd_pow_add_pow x 1
    apply Nat.not_prime_of_dvd_of_lt dv (by omega)
    have zz : x<x^3 := by simpa using Nat.pow_lt_pow_right (by omega : 1<x) (by decide : 1<3)
    omega

def counted (p j : ℕ) : Prop := p%3=1 ∨ j%2=0 ∨ j%3=0

instance (p j : ℕ) : Decidable (counted p j) := by unfold counted; infer_instance

theorem count_le {p e : ℕ} (off : ¬3∣p) : ((range e).filter (counted p)).card ≤ stages p e := by
  apply card_le_card
  intro j hj
  obtain ⟨a,b⟩:=mem_filter.mp hj
  exact mem_filter.mpr ⟨a,qualifies off b⟩

/-- The exact correction by the exponent modulo six retains partial blocks. -/
theorem lower_count (p e : ℕ) :
    ((range e).filter (counted p)).card =
      if p%3=1 then e else 4*(e/6) + e%6 - (if 2≤e%6 then 1 else 0) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have r2 := Nat.mod_mod_of_dvd e (by decide : 2∣6)
    have r3 := Nat.mod_mod_of_dvd e (by decide : 3∣6)
    have r6 : e%6=0 ∨ e%6=1 ∨ e%6=2 ∨ e%6=3 ∨ e%6=4 ∨ e%6=5 := by omega
    by_cases good : counted p e
    · simp only [range_add_one,filter_insert,if_pos good]
      rw [card_insert_of_notMem (by simp),ih]
      dsimp [counted] at good
      rcases r6 with r|r|r|r|r|r <;> simp [r] at r2 r3 <;> split_ifs <;> omega
    · simp only [range_add_one,filter_insert,if_neg good,ih]
      dsimp [counted] at good
      rcases r6 with r|r|r|r|r|r <;> simp [r] at r2 r3 <;> split_ifs <;> omega

end FiniteEight
#print axioms FiniteEight.lower_count

namespace FiniteEight
open FixedThreeForest OddSeed Finset

set_option maxRecDepth 2000 in
private theorem seed_weight {W} (h : Rules W) : W 3 257=2 := by
  have tw:=h.two 3
  have th:=h.three 3
  have p1:=h.shift 3 257 (by decide) (by decide)
  have p2:=h.shift 3 43 (by decide) (by decide)
  have p3:=h.shift 3 11 (by decide) (by decide)
  change W 3 257=W 3 (2*(3*43))+0 at p1
  change W 3 43=W 3 (2*(2*11))+0 at p2
  change W 3 11=W 3 (2*(2*3))+0 at p3
  rw [h.mult _ _ _ (by decide) (by decide),h.mult _ _ _ (by decide) (by decide)] at p1 p2 p3
  norm_num at tw th
  omega

private theorem seed_marks {W} (h : Rules W) {e : ℕ} (r : e%8=4) :
    1≤W 3 (3^e+1) ∧ 1≤W 7 (3^e+1) := by
  have od : Odd (e/4) := Nat.odd_iff.mpr (by omega)
  have into : 3^4+1∣3^e+1 := by
    have hd : 4*(e/4)=e := by omega
    conv_rhs => rw [←hd,pow_mul]
    simpa only [one_pow] using od.nat_add_dvd_pow_add_pow (3^4) 1
  have self7 := h.shift 7 7 (by decide) (by decide)
  have self3 := h.three 3
  have via (p : ℕ) (div : p∣42) (self : 1≤W p p) : 1≤W p (3^e+1) := by
    have v := weight_mono h p (by decide : 42≠0) div
    have q := h.shift p 41 (by decide) (by decide)
    have r := weight_mono h p (by positivity : 3^e+1≠0) ((by decide : 41∣3^4+1).trans into)
    change W p 41=W p 42+_ at q
    omega
  exact ⟨via 3 (by decide) (by simpa using self3.ge),via 7 (by decide) (by simp at self7; omega)⟩

theorem finite_budget {W} (h : Rules W) {m e : ℕ} (hm : Odd m) (r : e%8=4)
    (ternary : W 3 (256^m+1)+W 3 (3^e+1) ≤ e)
    (simple : ∀p,p.Prime → 5≤p → W p (256^m+1)+W p (3^e+1)≤1) :
    ¬3∣m ∧ 2*(∑p∈m.primeFactors,stages p (m.factorization p))+3≤e := by
  obtain ⟨three,seven⟩ := seed_marks h r
  have no7 : W 7 (256^m+1)=0 := by have := simple 7 (by decide) (by decide); omega
  have sum := all_towers h hm (fun p pr lb=>(Nat.le_add_right _ _).trans (simple p pr lb)) no7
  rw [seed_weight h] at sum
  exact ⟨not_three h hm no7,by omega⟩

/-- Passing all finitely supported marking tests at a single index already
imposes this bound, independently of a unitary-perfect realization or of later levels. -/
theorem marking_model {T : (ℕ→ℕ)→ℕ→ℕ→ℕ→ℕ}
    (rules : ∀g b c, T g b c 2=b ∧ T g b c 3=c ∧
      (∀x y:ℕ,x≠0 → y≠0 → T g b c (x*y)=T g b c x+T g b c y) ∧
      (∀p:ℕ,p.Prime → 3<p → T g b c p=g p+T g b c (p+1)))
    {m e : ℕ} (_hm : Odd m) (_r : e%8=4)
    (fits : ∀ (g:ℕ→ℕ) (B c:ℕ), (∀p,B<p → g p=0) →
      T g 0 c ((256^m+1)*(1+3^e))≤e*c+∑p∈range (B+1),g p) :
    ∃W, Rules W ∧ W 3 (256^m+1)+W 3 (3^e+1)≤e ∧
      ∀p,p.Prime → 5≤p → W p (256^m+1)+W p (3^e+1)≤1 := by
  let mark (b p : ℕ) := if 5≤b ∧ b=p then 1 else 0
  let W (b : ℕ) := T (mark b) (if b=2 then 1 else 0) (if b=3 then 1 else 0)
  have hr : Rules W := by
    constructor
    · intro b; exact (rules ..).2.2.1
    · intro b; exact (rules ..).1
    · intro b; exact (rules ..).2.1
    · intro b p pr lb
      rw [show W b p=mark b p+W b (p+1) from (rules ..).2.2.2 p pr (by omega)]
      by_cases eq : b=p <;> simp_all [mark,Nat.add_comm]
  refine ⟨W,hr,?_,?_⟩
  · have hs := fits (mark 3) 0 1 (by simp [mark])
    have eq := (rules (mark 3) 0 1).2.2.1 (256^m+1) (1+3^e) (by positivity) (by positivity)
    rw [eq] at hs
    simpa [W,mark,Nat.add_comm 1] using hs
  · intro p pr lb
    have hs := fits (mark p) p 0 (by intro q pq; simp [mark,show p≠q by omega])
    have eq := (rules (mark p) 0 0).2.2.1 (256^m+1) (1+3^e) (by positivity) (by positivity)
    rw [eq] at hs
    simpa [W,mark,lb,show p≠2 by omega,show p≠3 by omega,Nat.add_comm 1] using hs


theorem finite_marking {T : (ℕ→ℕ)→ℕ→ℕ→ℕ→ℕ}
    (rules : ∀g b c, T g b c 2=b ∧ T g b c 3=c ∧
      (∀x y:ℕ,x≠0 → y≠0 → T g b c (x*y)=T g b c x+T g b c y) ∧
      (∀p:ℕ,p.Prime → 3<p → T g b c p=g p+T g b c (p+1)))
    {m e : ℕ} (hm : Odd m) (r : e%8=4)
    (fits : ∀ (g:ℕ→ℕ) (B c:ℕ), (∀p,B<p → g p=0) →
      T g 0 c ((256^m+1)*(1+3^e))≤e*c+∑p∈range (B+1),g p) :
    ¬3∣m ∧ 2*(∑p∈m.primeFactors,stages p (m.factorization p))+3≤e := by
  obtain ⟨W,h,ternary,simple⟩:=marking_model rules hm r fits
  exact finite_budget h hm r ternary simple

end FiniteEight
#print axioms FiniteEight.finite_marking

namespace FiniteEight
open Finset

/-- Every individual prime exponent is at most 570 in the finite-marking
case e=764. If the prime is one modulo three the sharper limit is 380. -/
theorem prime_height {m p : ℕ} (ip : p∈m.primeFactors) (no3 : ¬3∣m)
    (budget : 2*(∑q∈m.primeFactors,stages q (m.factorization q))+3≤764) :
    m.factorization p≤570 ∧ (p%3=1 → m.factorization p≤380) := by
  have off : ¬3∣p := fun dv=>no3 (dv.trans (Nat.dvd_of_mem_primeFactors ip))
  have one := single_le_sum (f:=fun q=>stages q (m.factorization q)) (fun _ _=>Nat.zero_le _) ip
  have c := count_le (e:=m.factorization p) off
  rw [lower_count] at c
  split_ifs at c <;> constructor <;> omega

/-- Branches with only a few exponents congruent to 2 modulo 6 also
obey an aggregate refinement of the previous 760 bound. -/
theorem total_height {m : ℕ} (no3 : ¬3∣m)
    (budget : 2*(∑q∈m.primeFactors,stages q (m.factorization q))+3≤764) :
    2*(∑p∈m.primeFactors,m.factorization p) +
      (∑p∈m.primeFactors,if p%3=1 then m.factorization p else 0) ≤
      1140 + (m.primeFactors.filter (fun p=>p%3≠1 ∧ m.factorization p%6=2)).card := by
  let K := m.primeFactors
  let v := m.factorization
  have point (p : ℕ) (ip:p∈K) :
      2*v p + (if p%3=1 then v p else 0) ≤
        3*stages p (v p) + if p%3≠1 ∧ v p%6=2 then 1 else 0 := by
    have off : ¬3∣p := fun dv=>no3 (dv.trans (Nat.dvd_of_mem_primeFactors ip))
    have count := count_le (e:=v p) off
    rw [lower_count] at count
    split_ifs at * <;> omega
  have all := sum_le_sum point
  simp only [sum_add_distrib,←mul_sum,sum_boole] at all
  change 2*(∑p∈K,v p)+(∑p∈K,if p%3=1 then v p else 0) ≤
    3*(∑p∈K,stages p (v p))+(K.filter (fun p=>p%3≠1 ∧ v p%6=2)).card at all
  change 2*(∑p∈K,stages p (v p))+3≤764 at budget
  change 2*(∑p∈K,v p)+(∑p∈K,if p%3=1 then v p else 0) ≤
    1140+(K.filter (fun p=>p%3≠1 ∧ v p%6=2)).card
  omega

end FiniteEight
#print axioms FiniteEight.prime_height
#print axioms FiniteEight.total_height

namespace FiniteEight
open FixedThreeForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2 hiding H1 H2 main

/-- The residue-sensitive budget also holds for actual unitary perfect n with
3 as its unique repeated odd prime, at all ternary exponents 4 modulo 8. -/
theorem unitary_model {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (_hm : Odd m)
    (hbin : padicValNat 2 n=8*m) (r : n.factorization 3%8=4) :
    ∃W, Rules W ∧ W 3 (256^m+1)+W 3 (3^n.factorization 3+1)≤n.factorization 3 ∧
      ∀p,p.Prime → 5≤p → W p (256^m+1)+W p (3^n.factorization 3+1)≤1 := by
  classical
  obtain ⟨W,mult,two,three,shift⟩ := occurrence_weights
  let a:=padicValNat 2 n
  let e:=n.factorization 3
  have ha : n.factorization 2=a := Nat.factorization_def n Nat.prime_two
  have hn0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have pr := Nat.prime_of_mem_primeFactors hr
    have hpos := pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h =>
      hr3 ((hiff r).mp ⟨pr, hr2, (pr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (show n.factorization 3 ≠ 0 by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  obtain ⟨hP, bal⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one
    hn h3pf (by norm_num) simple
  have eligible : ∀ p ∈ P, p.Prime ∧ 5 ≤ p := by
    intro p hp
    obtain ⟨pr, ne2⟩ := hP p hp
    have ne3 : p ≠ 3 := by simpa only [Finset.mem_singleton] using (Finset.mem_filter.mp hp).2
    have lb := pr.two_le
    have ne4 : p ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ pr)
    exact ⟨pr, by omega⟩
  have identity : (2^a+1)*(3^e+1)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^e*(∏ p ∈ P, p) := by
    change (2^n.factorization 2+1)*(1+3^e)*(∏ p ∈ P, (p+1)) =
      2^(n.factorization 2+1)*3^e*(∏ p ∈ P, p) at bal
    simpa only [ha, Nat.add_comm 1] using bal
  have mark := account W mult shift eligible identity
  have absent (p : ℕ) (hp : p < 5) : p ∉ P := fun h => (eligible p h).2.not_gt hp
  have threes : W 3 (2^a+1) + W 3 (3^e+1) = e := by
    simpa [two, three, absent 3 (by decide)] using mark 3
  have collision (p : ℕ) (_ : p.Prime) (hp : 5 ≤ p) :
      W p (2^a+1) + W p (3^e+1) ≤ 1 := by
    rw [mark, two, three]
    split_ifs <;> omega
  have same : 2^a=256^m := by dsimp [a]; rw [hbin,pow_mul]; rfl
  rw [same] at threes
  refine ⟨W,⟨mult,two,three,shift⟩,threes.le,?_⟩
  simpa only [same] using collision


theorem unitary {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (hm : Odd m)
    (hbin : padicValNat 2 n=8*m) (r : n.factorization 3%8=4) :
    ¬3∣m ∧ 2*(∑p∈m.primeFactors,stages p (m.factorization p))+3≤n.factorization 3 := by
  obtain ⟨W,h,ternary,simple⟩:=unitary_model hn hiff hm hbin r
  exact finite_budget h hm r ternary simple

end FiniteEight
#print axioms FiniteEight.unitary

namespace ChargedSmoothTail
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def smoothSuccessor (q : ℕ) : Prop := ∀ r : ℕ, r.Prime → r ∣ q+1 → r=2 ∨ r=3
def weight (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1)

private theorem one_le_weight {p : ℕ} (hp : 2≤p) : 1≤weight p := by
  have h : (2:ℚ)≤p := by exact_mod_cast hp
  unfold weight
  apply (le_div_iff₀ (by linarith)).mpr
  linarith

private theorem boundary {B p : ℕ} (lo : 2≤B) (hp : B≤p) : weight p≤weight B := by
  have h : (2:ℚ)≤B := by exact_mod_cast lo
  have k : (B:ℚ)≤p := by exact_mod_cast hp
  unfold weight
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith

/-- Use a product bound on pure Mersenne leaves and a cutoff for the other leaves. -/
theorem component_bound {G t c B : ℕ} {P : Finset ℕ} {C : ℚ}
    (gp : 0<G) (pr : ∀p∈P,p.Prime ∧ 5≤p)
    (balance : G*(∏p∈P,(p+1))=(2^t*3^c)*(∏p∈P,p))
    (lo : 2≤B) (charged : ∀q∈P, smoothSuccessor q → 3∣q+1 → B≤q)
    (pure : ∀L⊆P,(∀p∈L,∃k:ℕ,p+1=2^k) → ∏p∈L,weight p≤C) :
    ((2^t*3^c:ℕ):ℚ)/G ≤ C*(weight B)^c := by
  classical
  let Z := 2^t*3^c
  have zp : 0<Z := by dsimp [Z]; positivity
  have only (r : ℕ) (rp : r.Prime) (dr : r∣Z) : r∈({2,3}:Finset ℕ) := by
    rcases rp.dvd_mul.mp dr with h|h
    · have same := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h)
      simp [same]
    · have same := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp (rp.dvd_of_dvd_pow h)
      simp [same]
  have eq : (2^0+1)*G*(∏p∈P,(p+1))=2^(0+1)*Z*(∏p∈P,p) := by
    simpa [Z,mul_assoc] using congrArg (fun x:ℕ=>2*x) balance
  have low (p : ℕ) (hp:p∈P) : 1+1/(p:ℚ)≤weight p := by
    have pl : (5:ℚ)≤p := by exact_mod_cast (pr p hp).2
    unfold weight
    apply (le_div_iff₀ (by linarith)).mpr
    field_simp [show (p:ℚ)≠0 by linarith]
    nlinarith
  obtain ⟨L,sub,leaf,cap⟩ := master_gen (m:=0)
    (fun p hp=> ⟨(pr p hp).1,by have := (pr p hp).2;omega⟩) only zp eq weight
    (fun p hp=>⟨low p hp,le_rfl⟩) (fun _ _ _ _ _ _ hh=>False.elim (hh rfl))
  have sm (p : ℕ) (hp:p∈L) : smoothSuccessor p := by
    intro r rp rd
    by_cases r2 : r=2
    · exact Or.inl r2
    · simpa using leaf p hp r rp r2 rd
  let A := L.filter (fun q=>¬3∣q+1)
  let H := L.filter (fun q=>3∣q+1)
  have pureA := pure A ((filter_subset ..).trans sub) (fun p hp=>by
    obtain ⟨mem,no⟩ := mem_filter.mp hp
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
    intro r rp d
    rcases sm p mem r rp d with h|h
    · exact h
    · exact (no (h ▸ d)).elim)
  have into : 3^H.card ∣ ∏p∈P,(p+1) := by
    calc 3^H.card ∣ ∏p∈H,(p+1) := by
           rw [←prod_const]; exact prod_dvd_prod_of_dvd _ _ (fun p hp=>(mem_filter.mp hp).2)
         _ ∣ ∏p∈P,(p+1) := prod_dvd_prod_of_subset H P _ ((filter_subset ..).trans sub)
  have cd : 3^H.card ∣ Z*∏p∈P,p := balance ▸ (into.trans (dvd_mul_left _ _))
  have o : ¬3∣∏p∈P,p := by
    intro bad
    obtain ⟨p,hp,d⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun p:ℕ=>p)).mp bad
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p hp).1).mp d
    have := (pr p hp).2; omega
  have cdiv : 3^H.card ∣ 3^c := by
    have a : (3^H.card).Coprime (∏p∈P,p) := (Nat.prime_three.coprime_iff_not_dvd.mpr o).pow_left _
    have b : (3^H.card).Coprime (2^t) := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
    exact b.dvd_of_dvd_mul_left (a.dvd_of_dvd_mul_right cd)
  have hcard : H.card≤c := (Nat.pow_dvd_pow_iff_le_right (by decide)).mp cdiv
  have pos (p : ℕ) (hp:p∈P) : 0≤weight p := zero_le_one.trans (one_le_weight ((by decide : 2≤5).trans (pr p hp).2))
  have hard : ∏p∈H,weight p ≤ (weight B)^c := by
    calc ∏p∈H,weight p ≤ ∏_p∈H,weight B := prod_le_prod
           (fun p hp=>pos p (sub (mem_filter.mp hp).1))
           (fun p hp=>boundary lo (charged p (sub (mem_filter.mp hp).1) (sm p (mem_filter.mp hp).1) (mem_filter.mp hp).2))
         _ = (weight B)^H.card := prod_const _
         _ ≤ (weight B)^c := pow_le_pow_right₀ (one_le_weight lo) hcard
  have ha : 0 ≤ ∏p∈H,weight p := prod_nonneg (fun p hp=>pos p (sub (mem_filter.mp hp).1))
  have ac : 0≤C := (prod_nonneg (fun p hp=>pos p (sub (mem_filter.mp hp).1))).trans pureA
  have both := mul_le_mul pureA hard ha ac
  have decomp : (∏p∈A,weight p)*(∏p∈H,weight p) = ∏p∈L,weight p := by
    simpa [A,H,mul_comm] using prod_filter_mul_prod_filter_not L (fun q=>3∣q+1) weight
  rw [decomp] at both
  norm_num at cap
  have gr : (0:ℚ)<G := by exact_mod_cast gp
  have zr : (0:ℚ)<Z := by exact_mod_cast zp
  change (Z:ℚ)/G ≤ _
  apply le_trans _ both
  apply (div_le_iff₀ gr).mpr
  field_simp at cap
  linarith

private theorem restricted_pure {P L : Finset ℕ}
    (prime : ∀q∈P,q.Prime ∧ 5≤q) (sub : L⊆P)
    (forms : ∀q∈L,∃k:ℕ,q+1=2^k) (b : ℕ)
    (absent : ∀q∈L,b≤q) (h : 128≤b) :
    ∏p∈L,weight p ≤ (8192/8190)*(32768/32767) := by
  classical
  let w (p:ℕ) : ℚ := if p∈L then weight p else 1
  have pos (q : ℕ) (hq:q∈L) : 1≤weight q := one_le_weight ((by decide : 2≤5).trans (prime q (sub hq)).2)
  have h1 (q : ℕ) : 1≤w q := by by_cases hq:q∈L <;> simp [w,hq,pos]
  have no (q : ℕ) (small:q≤127) : w q=1 := by
    have off : q∉L := by intro hit; have := absent q hit;omega
    simp [w,off]
  have cap := SmoothMersenne.mersenne_bound w L (fun q hq=>(prime q (sub hq)).1) forms
    (fun q hq=>by simp only [w,if_pos hq]; exact ⟨lt_of_lt_of_le zero_lt_one (pos q hq),le_rfl⟩)
    ⟨h1 _,h1 _,h1 _,h1 _⟩
  rw [no 3 (by decide),no 7 (by decide),no 31 (by decide),no 127 (by decide)] at cap
  simpa [w] using cap

/-- A common cutoff on both sorts of smooth leaves. -/
theorem cutoff {G t c B : ℕ} {P : Finset ℕ}
    (gp : 0<G) (pr : ∀p∈P,p.Prime ∧ 5≤p)
    (balance : G*(∏p∈P,(p+1))=(2^t*3^c)*(∏p∈P,p))
    (big : 128≤B) (clean : ∀q∈P,smoothSuccessor q → B≤q) :
    ((2^t*3^c:ℕ):ℚ)/G ≤ (8192/8190)*(32768/32767)*(weight B)^c := by
  apply component_bound gp pr balance (by omega) (fun q hq s _=>clean q hq s)
  intro L sub forms
  apply restricted_pure pr sub forms B _ big
  intro q hq
  apply clean q (sub hq)
  intro r rp rd
  obtain ⟨k,eq⟩ := forms q hq
  rw [eq] at rd
  exact Or.inl ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow rd))

theorem cutoff_2048 {G t c : ℕ} {P : Finset ℕ}
    (gp : 0<G) (pr : ∀p∈P,p.Prime ∧ 5≤p)
    (balance : G*(∏p∈P,(p+1))=(2^t*3^c)*(∏p∈P,p))
    (clean : ∀q∈P,smoothSuccessor q → 2048≤q) :
    ((2^t*3^c:ℕ):ℚ)/G ≤ (8192/8190)*(32768/32767)*(2049/2047)^c := by
  convert cutoff gp pr balance (by decide : 128≤2048) clean using 1
  norm_num [weight]

/-- Use a product bound on pure Mersenne leaves and a cutoff for the other leaves. -/
theorem split_component {G t c : ℕ} {P : Finset ℕ} {C D : ℚ}
    (gp : 0<G) (pr : ∀p∈P,p.Prime ∧ 5≤p)
    (balance : G*(∏p∈P,(p+1))=(2^t*3^c)*(∏p∈P,p))
    (charged : ∀H⊆P,(∀q∈H,smoothSuccessor q ∧ 3∣q+1) → H.card≤c → ∏q∈H,weight q≤D)
    (pure : ∀L⊆P,(∀p∈L,∃k:ℕ,p+1=2^k) → ∏p∈L,weight p≤C) :
    ((2^t*3^c:ℕ):ℚ)/G ≤ C*D := by
  classical
  let Z := 2^t*3^c
  have zp : 0<Z := by dsimp [Z]; positivity
  have only (r : ℕ) (rp : r.Prime) (dr : r∣Z) : r∈({2,3}:Finset ℕ) := by
    rcases rp.dvd_mul.mp dr with h|h
    · have same := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow h)
      simp [same]
    · have same := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp (rp.dvd_of_dvd_pow h)
      simp [same]
  have eq : (2^0+1)*G*(∏p∈P,(p+1))=2^(0+1)*Z*(∏p∈P,p) := by
    simpa [Z,mul_assoc] using congrArg (fun x:ℕ=>2*x) balance
  have low (p : ℕ) (hp:p∈P) : 1+1/(p:ℚ)≤weight p := by
    have pl : (5:ℚ)≤p := by exact_mod_cast (pr p hp).2
    unfold weight
    apply (le_div_iff₀ (by linarith)).mpr
    field_simp [show (p:ℚ)≠0 by linarith]
    nlinarith
  obtain ⟨L,sub,leaf,cap⟩ := master_gen (m:=0)
    (fun p hp=> ⟨(pr p hp).1,by have := (pr p hp).2;omega⟩) only zp eq weight
    (fun p hp=>⟨low p hp,le_rfl⟩) (fun _ _ _ _ _ _ hh=>False.elim (hh rfl))
  have sm (p : ℕ) (hp:p∈L) : smoothSuccessor p := by
    intro r rp rd
    by_cases r2 : r=2
    · exact Or.inl r2
    · simpa using leaf p hp r rp r2 rd
  let A := L.filter (fun q=>¬3∣q+1)
  let H := L.filter (fun q=>3∣q+1)
  have pureA := pure A ((filter_subset ..).trans sub) (fun p hp=>by
    obtain ⟨mem,no⟩ := mem_filter.mp hp
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) ?_⟩
    intro r rp d
    rcases sm p mem r rp d with h|h
    · exact h
    · exact (no (h ▸ d)).elim)
  have into : 3^H.card ∣ ∏p∈P,(p+1) := by
    calc 3^H.card ∣ ∏p∈H,(p+1) := by
           rw [←prod_const]; exact prod_dvd_prod_of_dvd _ _ (fun p hp=>(mem_filter.mp hp).2)
         _ ∣ ∏p∈P,(p+1) := prod_dvd_prod_of_subset H P _ ((filter_subset ..).trans sub)
  have cd : 3^H.card ∣ Z*∏p∈P,p := balance ▸ (into.trans (dvd_mul_left _ _))
  have o : ¬3∣∏p∈P,p := by
    intro bad
    obtain ⟨p,hp,d⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun p:ℕ=>p)).mp bad
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p hp).1).mp d
    have := (pr p hp).2; omega
  have cdiv : 3^H.card ∣ 3^c := by
    have a : (3^H.card).Coprime (∏p∈P,p) := (Nat.prime_three.coprime_iff_not_dvd.mpr o).pow_left _
    have b : (3^H.card).Coprime (2^t) := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
    exact b.dvd_of_dvd_mul_left (a.dvd_of_dvd_mul_right cd)
  have hcard : H.card≤c := (Nat.pow_dvd_pow_iff_le_right (by decide)).mp cdiv
  have pos (p : ℕ) (hp:p∈P) : 0≤weight p := zero_le_one.trans (one_le_weight ((by decide : 2≤5).trans (pr p hp).2))
  have hard := charged H ((filter_subset ..).trans sub)
    (fun q hq=> ⟨sm q (mem_filter.mp hq).1,(mem_filter.mp hq).2⟩) hcard
  have ha : 0 ≤ ∏p∈H,weight p := prod_nonneg (fun p hp=>pos p (sub (mem_filter.mp hp).1))
  have ac : 0≤C := (prod_nonneg (fun p hp=>pos p (sub (mem_filter.mp hp).1))).trans pureA
  have both := mul_le_mul pureA hard ha ac
  have decomp : (∏p∈A,weight p)*(∏p∈H,weight p) = ∏p∈L,weight p := by
    simpa [A,H,mul_comm] using prod_filter_mul_prod_filter_not L (fun q=>3∣q+1) weight
  rw [decomp] at both
  norm_num at cap
  have gr : (0:ℚ)<G := by exact_mod_cast gp
  have zr : (0:ℚ)<Z := by exact_mod_cast zp
  change (Z:ℚ)/G ≤ _
  apply le_trans _ both
  apply (div_le_iff₀ gr).mpr
  field_simp at cap
  linarith

/-- A finite set of smaller charged leaves contributes its product once, while
the remaining charged leaves use a common cutoff. -/
theorem middle_cutoff {G t c B : ℕ} {P E : Finset ℕ} {M : ℚ}
    (gp : 0<G) (pr : ∀p∈P,p.Prime ∧ 5≤p)
    (balance : G*(∏p∈P,(p+1))=(2^t*3^c)*(∏p∈P,p)) (big : 2≤B)
    (pure : ∀q∈P,(∃k:ℕ,q+1=2^k) → 128≤q)
    (clean : ∀q∈P,smoothSuccessor q → 3∣q+1 → q∈E ∨ B≤q)
    (lo : ∀q∈E,2≤q) (cap : ∏q∈E,weight q≤M) :
    ((2^t*3^c:ℕ):ℚ)/G ≤ (8192/8190)*(32768/32767)*M*(weight B)^c := by
  classical
  rw [mul_assoc ((8192/8190:ℚ)*(32768/32767))]
  apply split_component gp pr balance
  · intro H sub smooth card
    let A := H.filter (·∈E)
    let D := H.filter (·∉E)
    have pa {q : ℕ} (hq:q∈H) : 0≤weight q :=
      zero_le_one.trans (one_le_weight ((by decide : 2≤5).trans (pr q (sub hq)).2))
    have low := (prod_le_prod_of_subset_of_one_le (f:=weight)
      (show A⊆E from fun q hq=>(mem_filter.mp hq).2)
      (fun q hq=>(pa (mem_filter.mp hq).1))
      (fun q hq _=>one_le_weight (lo q hq))).trans cap
    have high : (∏q∈D, weight q)≤(weight B)^c := by
      calc ∏q∈D,weight q ≤ ∏_q∈D,weight B := by
             apply prod_le_prod (fun q hq=>pa (mem_filter.mp hq).1)
             intro q hq
             obtain ⟨mem,off⟩ := mem_filter.mp hq
             exact boundary big ((clean q (sub mem) (smooth q mem).1 (smooth q mem).2).resolve_left off)
           _ = (weight B)^D.card := prod_const _
           _ ≤ _ := pow_le_pow_right₀ (one_le_weight big) ((card_le_card (filter_subset ..)).trans card)
    have ha : 0≤M := (prod_nonneg (fun q hq=>pa (mem_filter.mp hq).1)).trans low
    have hd : 0≤∏q∈D,weight q := prod_nonneg (fun q hq=>pa (mem_filter.mp hq).1)
    exact (prod_filter_mul_prod_filter_not H (·∈E) weight).symm.le.trans (mul_le_mul low high hd ha)
  · intro L sub forms
    apply restricted_pure pr sub forms 128 _ le_rfl
    exact fun q hq=>pure q (sub hq) (forms q hq)

end ChargedSmoothTail
#print axioms ChargedSmoothTail.middle_cutoff

namespace ScarceMillion
open Finset ChargedSmoothTail

def allSmooth : Finset ℕ := {5,7,11,17,23,31,47,53,71,107,127,191,383,431,647,863,971,1151,2591,4373,6143,6911,8191,8747,13121,15551,23327,27647,62207,73727,131071,139967,165887,294911,314927,442367,472391,497663,524287,786431,995327}

theorem small_complete {p : ℕ} (prime : p.Prime) (eligible : 5≤p) (bound : p≤1000000)
    (smooth : ∀q∈(p+1).primeFactors, q=2 ∨ q=3) : p∈allSmooth := by
  let x:=(p+1).factorization 2
  let y:=(p+1).factorization 3
  have sub : (p+1).primeFactors ⊆ ({2,3}:Finset ℕ) := fun q hq=>by simpa using smooth q hq
  have eq : 2^x*3^y=p+1 := by
    have ext:= Finset.prod_subset (f:=fun q=>q^(p+1).factorization q) sub (by
      intro q _ off
      have z : (p+1).factorization q=0 := Finsupp.notMem_support_iff.mp off
      rw [z,pow_zero])
    rw [Finset.prod_insert (by decide),Finset.prod_singleton] at ext
    exact ext.symm.trans (Nat.prod_primeFactors_pow_factorization (n:=p+1) (by omega)).symm
  have lx : x<20 := by
    by_contra! no
    have l:=Nat.pow_le_pow_right (by decide : 0<2) no
    have one := Nat.le_mul_of_pos_right (2^x) (by positivity : 0<3^y)
    omega
  have ly : y<13 := by
    by_contra! no
    have l:=Nat.pow_le_pow_right (by decide : 0<3) no
    have one := Nat.le_mul_of_pos_left (3^y) (by positivity : 0<2^x)
    omega
  let divisors : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,47,53,71,73,107,113,131,191,197,421,431,439}
  have proper : ∀d∈divisors, 1<d := by decide +kernel
  have table : ∀ (u : Fin 20) (v : Fin 13), let z:=2^u.val*3^v.val-1
      z≤1000000 → 5≤z → z∈allSmooth ∨ ∃d∈divisors, d∣z ∧ d<z := by decide +kernel
  have out := table ⟨x,lx⟩ ⟨y,ly⟩
  dsimp only at out
  rw [eq] at out
  rcases out bound eligible with mem | ⟨d,dm,dv,lt⟩
  · exact mem
  · rcases (Nat.dvd_prime prime).mp dv with one|same
    · have := proper d dm; omega
    · omega


def lowMarks : Finset ℕ := {5,7,11,17,23,31,47,53,71,107,127,191,383,431}
def lowMiddle : Finset ℕ := {647,863,971,1151,2591,4373,6143,6911,8747,13121,15551,23327,27647,62207,73727,139967,165887,294911,314927,442367,472391,497663,786431,995327}
def highMarks : Finset ℕ := {5,7,11,17,23,31,47,53,71,107,127,191,383,431,647,863,971,1151,2591,4373}
def highMiddle : Finset ℕ := {6143,6911,8747,13121,15551,23327,27647,62207,73727,139967,165887,294911,314927,442367,472391,497663,786431,995327}
def marks (strong : Bool) := if strong then highMarks else lowMarks
def middle (strong : Bool) := if strong then highMiddle else lowMiddle
def numerator (strong : Bool) : ℕ := if strong then 10015 else 1012
def denominator (strong : Bool) : ℕ := if strong then 10000 else 1000
def head (strong : Bool) : ℚ := (numerator strong : ℚ)/(denominator strong : ℚ)
def tail (strong : Bool) : ℚ := (8192/8190)*(32768/32767)*head strong
def step : ℚ := 1000001/999999
def charge (strong : Bool) : ℕ := if strong then 253 else 53

theorem available_count (strong : Bool) :
    (((marks strong).erase 7).erase 11).card = (if strong then 18 else 12) := by
  cases strong <;> decide +kernel

theorem upper {G t c : ℕ} {P : Finset ℕ} (strong : Bool)
    (gp : 0<G) (pr : ∀p∈P,p.Prime ∧ 5≤p)
    (balance : G*(∏p∈P,(p+1))=(2^t*3^c)*(∏p∈P,p))
    (off : ∀q∈P,q∉marks strong) :
    ((2^t*3^c:ℕ):ℚ)/G ≤ tail strong * step^c := by
  have markTable : ∀q∈allSmooth, q∉marks strong →
      128≤q ∧ (3∣q+1 → q∈middle strong) := by cases strong <;> decide +kernel
  have entry (q : ℕ) (hq:q∈P) (sm:smoothSuccessor q) (small:q≤1000000) : q∈allSmooth :=
    small_complete (pr q hq).1 (pr q hq).2 small (fun r hr=>
      sm r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr))
  have pure (q : ℕ) (hq:q∈P) (mers : ∃k:ℕ,q+1=2^k) : 128≤q := by
    by_contra! short
    apply (not_le_of_gt short) ((markTable q (entry q hq ?_ (by omega)) (off q hq)).1)
    intro l pl d
    obtain ⟨k,eq⟩ := mers
    rw [eq] at d
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq pl Nat.prime_two).mp (pl.dvd_of_dvd_pow d))
  have charged (q : ℕ) (hq:q∈P) (sm:smoothSuccessor q) (d:3∣q+1) :
      q∈middle strong ∨ 1000000≤q := by
    by_cases small : q≤1000000
    · exact Or.inl ((markTable q (entry q hq sm small) (off q hq)).2 d)
    · exact Or.inr (by omega)
  have lo : ∀q∈middle strong,2≤q := by cases strong <;> decide +kernel
  have cap : ∏q∈middle strong,weight q≤head strong := by cases strong <;> decide +kernel
  have up:=middle_cutoff gp pr balance (by decide : 2≤1000000) pure charged lo cap
  have eq : weight 1000000=step := by norm_num [weight,step]
  simpa only [tail,eq] using up

theorem gap (strong : Bool) {c : ℕ} (pos : 0<c) (small : c<charge strong) :
    257*3^c≤256*2^(Nat.log2 (3^c)+1) ∧
    tail strong*step^c*(2:ℚ)^(Nat.log2 (3^c)) < 3^c := by
  have finite : ∀ (b : Bool) (i : Fin 253), (0 < i.val) → i.val < charge b →
      257*3^i.val≤256*2^(Nat.log2 (3^i.val)+1) ∧
      (8192:ℕ)*32768*numerator b*1000001^i.val*2^(Nat.log2 (3^i.val)) <
        3^i.val*(8190*32767*denominator b*999999^i.val) := by decide +kernel
  have lt : c<253 := small.trans_le (by cases strong <;> decide)
  obtain ⟨below, above⟩ := finite strong ⟨c,lt⟩ pos small
  refine ⟨below,?_⟩
  have real : (8192:ℚ)*32768*(numerator strong)*1000001^c*2^(Nat.log2 (3^c)) <
      3^c*(8190*32767*(denominator strong)*999999^c) := by exact_mod_cast above
  have hd : (0:ℚ)<denominator strong := by cases strong <;> decide +kernel
  have den : (0:ℚ)<8190*32767*(denominator strong)*999999^c := by positivity
  have bound := (div_lt_iff₀ den).mpr real
  calc
    tail strong*step^c*(2:ℚ)^(Nat.log2 (3^c)) =
        (8192*32768*(numerator strong)*1000001^c*2^(Nat.log2 (3^c)))/
          (8190*32767*(denominator strong)*999999^c) := by
          unfold tail step head
          rw [div_pow]
          field_simp
    _ < 3^c := bound
theorem incompatible (strong : Bool) {d k t c G : ℕ} (hd : 8≤d) (positive : 0<c) (low : c<charge strong)
    (eqn : (2^d+1)*G=2^d*2^k+1) (mass : G≤2^t*3^c)
    (upper : ((2:ℚ)^t*3^c)≤G*(tail strong*step^c)) : False := by
  have D : 256≤2^d := Nat.pow_le_pow_right (by decide : 0<2) hd
  have gp : 0<G := by by_contra! z; simp [show G=0 by omega] at eqn
  have gy : G≤2^k := by nlinarith only [eqn,D]
  have diff := Nat.sub_add_cancel gy
  have shift : 2^d*(2^k-G)+1=G := by nlinarith only [eqn,congrArg (2^d*·) diff]
  have close : 256*2^k<257*G := by
    have q := Nat.mul_le_mul_right (2^k-G) D
    omega
  obtain ⟨discrete,separate⟩ := gap strong positive low
  let j := Nat.log2 (3^c)
  have index : k≤t+j := by
    by_contra! no
    have pow := Nat.pow_le_pow_right (by decide : 0<2) (show t+(j+1)≤k by omega)
    rw [pow_add] at pow
    have a := Nat.mul_le_mul_left (2^t) discrete
    have b := Nat.mul_le_mul_left 256 pow
    change _ ≤ 2^t * (256*2^(j+1)) at a
    nlinarith only [close,a,b,Nat.mul_le_mul_left 257 mass]
  have yq : (G:ℚ)≤2^t*(2:ℚ)^j := by
    have cap := gy.trans (Nat.pow_le_pow_right (by decide : 0<2) index)
    rw [pow_add] at cap
    exact_mod_cast cap
  have posRatio : (0:ℚ)≤tail strong*step^c := by
    cases strong <;> norm_num [tail,step,head,numerator,denominator]
  have chain := upper.trans (mul_le_mul_of_nonneg_right yq posRatio)
  have rearr : (2:ℚ)^t*3^c ≤ 2^t*(tail strong*step^c*2^j) := by linarith only [chain]
  exact (not_lt_of_ge (le_of_mul_le_mul_left rearr (by positivity : (0:ℚ)<2^t))) separate

/-- With all the indicated marks absent, the closed component has either zero
or the stated minimum ternary weight. -/
theorem charge_floor (strong : Bool) {G d k t c : ℕ} {P : Finset ℕ}
    (gp : 0<G) (pr : ∀p∈P,p.Prime ∧ 5≤p)
    (balance : G*(∏p∈P,(p+1))=(2^t*3^c)*(∏p∈P,p))
    (off : ∀q∈P,q∉marks strong) (hd : 8≤d)
    (eqn : (2^d+1)*G=2^d*2^k+1) (mass : G≤2^t*3^c) (pos : 0<c) :
    charge strong ≤ c := by
  by_contra! small
  have cap:=upper strong gp pr balance off
  have gq : (0:ℚ)<G := by exact_mod_cast gp
  have up := (div_le_iff₀ gq).mp cap
  push_cast at up
  exact incompatible strong hd pos small eqn mass (by simpa [mul_comm] using up)

end ScarceMillion
#print axioms ScarceMillion.small_complete
#print axioms ScarceMillion.available_count
#print axioms ScarceMillion.upper
#print axioms ScarceMillion.gap
#print axioms ScarceMillion.charge_floor


namespace ScarceSmooth
open Finset FixedThreeForest FiniteEight OddSeed
/-- Every composite successor of a predecessor exponent costs two copies
of 3. These charges add along a single tower even without a mass bound. -/
private theorem tower_weighted {price : ℕ} (V : ℕ→ℕ) (mult : ∀x y,x≠0 → y≠0 → V (x*y)=V x+V y)
    {m p v : ℕ} (hm : Odd m) (po : Odd p) (p2 : 2≤p) (pv : p^v∣m)
    (localCost : ∀d k g:ℕ, 8≤d → d≤k → (2^d+1)*g=2^d*2^k+1 → g∣256^m+1 →
      ¬(d+1).Prime → price≤V g) :
    price*stages p v ≤ V (layer 256 (p^v)) := by
  let a (j : ℕ) := 256^(p^j)+1
  have base (j : ℕ) : a j=2^(8*p^j)+1 := by simp only [a,pow_mul]; rfl
  have toMain {j : ℕ} (jv : j≤v) : a j∣256^m+1 := by
    obtain ⟨k,eq⟩ := (pow_dvd_pow p jv).trans pv
    have odd := (Nat.odd_mul.mp (eq ▸ hm)).2
    rw [eq,pow_mul]; simpa only [a,one_pow] using odd.nat_add_dvd_pow_add_pow (256^(p^j)) 1
  have grow (j : ℕ) (jv : j≤v) : V 257 + price*stages p j ≤ V (a j) := by
    induction j with
    | zero => simp [a,stages]
    | succ j ih =>
      let d:=8*p^j
      let g:=layer (2^d) p
      have eq : (2^d+1)*g=a (j+1) := by
        rw [base,pow_succ,←Nat.mul_assoc]
        change (2^d+1)*g=2^(d*p)+1
        rw [pow_mul 2 d p]
        exact layer_eq _ po
      have dp : 8≤d := by dsimp [d]; have := Nat.pow_pos (by omega : 0<p) (n:=j); omega
      have beta : d+d*(p-1)=d*p := by
        calc _ = d*(1+(p-1)) := by ring
             _ = d*p := by congr 1; omega
      have rel : (2^d+1)*g=2^d*2^(d*(p-1))+1 := by
        rw [←pow_add,beta,pow_mul 2 d p]; exact layer_eq _ po
      have dvd : g∣256^m+1 := (show g∣a (j+1) by rw [←eq]; exact dvd_mul_left _ _).trans (toMain jv)
      have gp := layer_pos (2^d) po
      have acc : V (a j)+V g=V (a (j+1)) := by rw [←eq,base,mult _ _ (by positivity) gp.ne']
      have prev := ih (by omega)
      by_cases comp : ¬(8*p^j+1).Prime
      · have v := localCost d _ g dp (by simpa using Nat.mul_le_mul_left d (show 1≤p-1 by omega)) rel dvd comp
        have step : stages p (j+1)=stages p j+1 := by simp [stages,range_add_one,filter_insert,comp]
        rw [step,Nat.mul_add,Nat.mul_one]
        omega
      · have step : stages p (j+1)=stages p j := by simp [stages,range_add_one,filter_insert,comp]
        rw [step]
        omega
  have out := grow v le_rfl
  have eq := layer_eq 256 (po.pow (n:=v))
  have endw : V (a v)=V 257 + V (layer 256 (p^v)) := by
    change V (256^(p^v)+1)=_
    rw [←eq,mult _ _ (by decide) (layer_pos 256 po.pow).ne']
  omega

/-- Odd prime-power towers with different base primes are coprime after
normalization, so a finite marking suffices to bound their total cost. -/
theorem weighted_sum {price : ℕ} (V : ℕ→ℕ) (mult : ∀x y,x≠0 → y≠0 → V (x*y)=V x+V y)
    {m : ℕ} (hm : Odd m)
    (localCost : ∀d k g:ℕ, 8≤d → d≤k → (2^d+1)*g=2^d*2^k+1 → g∣256^m+1 →
      ¬(d+1).Prime → price≤V g) :
    V 257 + price*(∑p∈m.primeFactors,stages p (m.factorization p)) ≤ V (256^m+1) := by
  let K:=m.primeFactors
  let u (p : ℕ):=p^m.factorization p
  let f (p : ℕ):=layer 256 (u p)
  have odd (p : ℕ) (ip : p∈K) : Odd p := by
    obtain ⟨t,eq⟩:=Nat.dvd_of_mem_primeFactors ip
    exact (Nat.odd_mul.mp (eq ▸ hm)).1
  have pos (p : ℕ) (ip : p∈K) : 0<f p := layer_pos 256 (odd p ip).pow
  have aux (S : Finset ℕ) (sub : S⊆K) :
      (∏p∈S,f p)∣layer 256 m ∧ V (∏p∈S,f p)=∑p∈S,V (f p) := by
    induction S using Finset.induction_on with
    | empty => have eq:=mult 1 1 (by decide) (by decide); simp at eq ⊢; omega
    | insert p S off ih =>
      have ip := sub (mem_insert_self p S)
      have inc : S⊆K := fun q hq=>sub (mem_insert_of_mem hq)
      obtain ⟨dv,w⟩ := ih inc
      have cop : (f p).Coprime (∏q∈S,f q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q iq
        apply coprime_layers 256 (odd p ip).pow (odd q (inc iq)).pow
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ip) (Nat.prime_of_mem_primeFactors (inc iq))).mpr
          (fun eq=>off (eq ▸ iq))).pow _ _
      rw [prod_insert off,sum_insert off,mult _ _ (pos p ip).ne' (prod_pos (fun q iq=>pos q (inc iq))).ne',w]
      exact ⟨cop.mul_dvd_of_dvd_of_dvd (layer_dvd 256 hm (Nat.ordProj_dvd m p)) dv,rfl⟩
  obtain ⟨sub,w⟩ := aux K (fun _ i=>i)
  have sum := sum_le_sum (fun p (ip:p∈K)=>tower_weighted V mult hm (odd p ip) (Nat.prime_of_mem_primeFactors ip).two_le
    (Nat.ordProj_dvd m p) localCost)
  have mono {x y:ℕ} (hy:y≠0) (dv:x∣y) : V x≤V y := by
    obtain ⟨z,eq⟩ := dv
    have both : x*z≠0 := eq ▸ hy
    rw [eq,mult x z (left_ne_zero_of_mul both) (right_ne_zero_of_mul both)]
    omega
  have b := mono (layer_pos 256 hm).ne' sub
  rw [w] at b
  rw [←mul_sum] at sum
  rw [←layer_eq 256 hm,mult _ _ (by decide) (layer_pos 256 hm).ne']
  exact Nat.add_le_add_left (sum.trans b) _


end ScarceSmooth
#print axioms ScarceSmooth.weighted_sum

namespace SmoothBudgets
open Finset FixedThreeForest FiniteEight

def stock (S : Finset ℕ) (W : ℕ→ℕ→ℕ) (x : ℕ) := ∑b∈S,W b x

def budget (S T : Finset ℕ) (W : ℕ→ℕ→ℕ) (x : ℕ) :=
  W 3 x + 51*stock S W x + 200*stock T W x

theorem mult (S T : Finset ℕ) {W} (h : Rules W) {x y : ℕ} (hx : x≠0) (hy : y≠0) :
    budget S T W (x*y)=budget S T W x+budget S T W y := by
  simp only [budget,stock,h.mult _ _ _ hx hy,sum_add_distrib,Nat.mul_add]
  omega

/-- A certificate about one finite forest suffices for every block. -/
def Forbids (S : Finset ℕ) (threshold : ℕ) : Prop :=
  ∀ {d k t c g : ℕ} {P : Finset ℕ}, 8≤d → 0<c → c<threshold →
    (2^d+1)*g=2^d*2^k+1 → 0<g → g≤2^t*3^c →
    (∀p∈P,p.Prime ∧ 5≤p) → (∀p∈P,p∉S) →
    g*(∏p∈P,(p+1))=(2^t*3^c)*(∏p∈P,p) → False

theorem clean_cost {S : Finset ℕ} {threshold : ℕ} (certificate : Forbids S threshold)
    {W} (h : Rules W) {d k g : ℕ} (hd : 8≤d) (eqn : (2^d+1)*g=2^d*2^k+1)
    (nonzero : 0<W 3 g) (simple : ∀p,p.Prime → 5≤p → W p g≤1)
    (unused : stock S W g=0) : threshold≤W 3 g := by
  by_contra! low
  have gp : 0<g := by by_contra! z; simp [show g=0 by omega] at eqn
  obtain ⟨L,hL,cnt,bal⟩:=occurrence_list h g gp
  have nd : L.Nodup := List.nodup_iff_count_le_one.mpr (fun p=>by
    by_cases hp : p∈L
    · obtain ⟨pr,lb⟩:=hL p hp
      rw [cnt p pr lb]; exact simple p pr lb
    · simp [List.count_eq_zero_of_not_mem hp])
  let P := L.toFinset
  have pr (p : ℕ) (hp : p∈P) : p.Prime ∧ 5≤p := hL p (List.mem_toFinset.mp hp)
  apply certificate hd nonzero low eqn gp (mass_ge h gp) pr
  · intro p hp inside
    have seen:=List.count_pos_iff.mpr (List.mem_toFinset.mp hp)
    rw [cnt _ (pr p hp).1 (pr p hp).2] at seen
    have sum:=single_le_sum (f:=fun b=>W b g) (fun _ _=>Nat.zero_le _) inside
    change (∑b∈S,W b g)=0 at unused
    omega
  · dsimp only [P]
    rw [List.prod_toFinset _ nd,List.prod_toFinset _ nd]
    simpa using bal

/-- Two disjoint allocations of scarce marks suffice to bound the total number
of positions. A low-cost block spends one of the marks in each relevant set. -/
theorem price {S T : Finset ℕ} (low : Forbids S 53) (high : Forbids T 253)
    {W} (h : Rules W) {d k g : ℕ} (hd : 8≤d) (dk : d≤k)
    (eqn : (2^d+1)*g=2^d*2^k+1) (simple : ∀p,p.Prime → 5≤p → W p g≤1)
    (no7 : W 7 g=0) (comp : ¬(d+1).Prime) : 253≤budget S T W g := by
  have two:=composite_cost h (by omega) dk eqn simple no7 comp
  have min : 53≤W 3 g+51*stock S W g := by
    by_cases z : stock S W g=0
    · have := clean_cost low h hd eqn (by omega) simple z; omega
    · omega
  by_cases z : stock T W g=0
  · have := clean_cost high h hd eqn (by omega) simple z
    dsimp only [budget]; omega
  · dsimp only [budget]; omega

set_option maxRecDepth 2000 in
private theorem eleven {W} (h : Rules W) : 1≤W 11 257 := by
  have own:=h.shift 11 11 (by decide) (by decide)
  have core:=h.shift 11 43 (by decide) (by decide)
  have through:=h.shift 11 257 (by decide) (by decide)
  have a:=weight_mono h 11 (by decide : 44≠0) (by decide : 11∣44)
  have b:=weight_mono h 11 (by decide : 258≠0) (by decide : 43∣258)
  norm_num at own core through
  omega

theorem stock_bound {W} (h : Rules W) {S : Finset ℕ} (prime : ∀p∈S,p.Prime ∧ 5≤p)
    (s7 : 7∈S) (s11 : 11∈S) {m : ℕ} (no7 : W 7 (256^m+1)=0)
    (simple : ∀p,p.Prime → 5≤p → W p (256^m+1)≤1) :
    stock S W (256^m+1)≤((S.erase 7).erase 11).card+stock S W 257 := by
  let A:=256^m+1
  have b := sum_le_sum (s:=S.erase 7) (f:=fun p=>W p A) (g:=fun _=>1) (fun p hp=>
    simple p (prime p (mem_of_mem_erase hp)).1 (prime p (mem_of_mem_erase hp)).2)
  have use:=(eleven h).trans (single_le_sum (f:=fun p=>W p 257) (fun _ _=>Nat.zero_le _) s11)
  have eq : stock S W A = ∑p∈S.erase 7,W p A := by
    dsimp only [stock]
    rw [←add_sum_erase _ (fun p=>W p A) s7,no7,zero_add]
  rw [sum_const,smul_eq_mul,mul_one] at b
  have cut:=card_erase_add_one (mem_erase.mpr ⟨(by decide : (11:ℕ)≠7),s11⟩)
  change 1 ≤ stock S W 257 at use
  rw [eq]
  omega

theorem stages_bound {S T : Finset ℕ} (low : Forbids S 53) (high : Forbids T 253)
    (ps : ∀p∈S,p.Prime ∧ 5≤p) (pt : ∀p∈T,p.Prime ∧ 5≤p)
    (s7 : 7∈S) (s11 : 11∈S) (t7 : 7∈T) (t11 : 11∈T)
    {W} (h : Rules W) {m : ℕ} (hm : Odd m)
    (ternary : W 3 (256^m+1)+W 3 (3^764+1)≤764)
    (simple : ∀p,p.Prime → 5≤p → W p (256^m+1)+W p (3^764+1)≤1) :
    ¬3∣m ∧ 253*(∑p∈m.primeFactors,stages p (m.factorization p))≤
      761+51*((S.erase 7).erase 11).card+200*((T.erase 7).erase 11).card := by
  let A:=256^m+1
  have mark:=FiniteEight.seed_marks h (e:=764) (by decide)
  have clean : W 7 A=0 := by have := simple 7 (by decide) (by decide); dsimp only [A]; omega
  have cap (p : ℕ) (pp : p.Prime) (lb : 5≤p) : W p A≤1 :=
    (Nat.le_add_right _ _).trans (simple p pp lb)
  have es:=stock_bound h ps s7 s11 clean cap
  have et:=stock_bound h pt t7 t11 clean cap
  have all := ScarceSmooth.weighted_sum (budget S T W) (fun _ _=>mult S T h) hm (by
    intro d k g hd dk eq dvd comp
    have mono (p : ℕ) := weight_mono h p (by positivity : 256^m+1≠0) dvd
    have no : W 7 g=0 := by have := mono 7; change W 7 (256^m+1)=0 at clean; omega
    exact price low high h hd dk eq (fun p pr lb=>(mono p).trans (cap p pr lb)) no comp)
  have seed:=FiniteEight.seed_weight h
  dsimp only [budget] at all
  exact ⟨not_three h hm clean,by omega⟩

end SmoothBudgets
#print axioms SmoothBudgets.stages_bound

namespace FiniteMiddle
open Finset FixedThreeForest FiniteEight ScarceMillion SmoothBudgets

set_option maxRecDepth 10000 in
theorem stages19 {W} (h : Rules W) {m : ℕ} (hm : Odd m)
    (ternary : W 3 (256^m+1)+W 3 (3^764+1)≤764)
    (simple : ∀p,p.Prime → 5≤p → W p (256^m+1)+W p (3^764+1)≤1) :
    ¬3∣m ∧ (∑p∈m.primeFactors,stages p (m.factorization p))≤19 := by
  have cert (b : Bool) : Forbids (marks b) (charge b) := by
    intro d k t c g P hd pos low eq gp ge pr off bal
    exact (not_le_of_gt low) (charge_floor b gp pr bal off hd eq ge pos)
  have prime (b : Bool) : ∀p∈marks b,p.Prime ∧ 5≤p := by
    intro p ip
    cases b
    · simp only [marks, lowMarks, Bool.false_eq_true, if_false, mem_insert, mem_singleton] at ip
      rcases ip with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    · simp only [marks, highMarks, if_true, mem_insert, mem_singleton] at ip
      rcases ip with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have seven (b : Bool) : 7∈marks b := by cases b <;> decide
  have eleven (b : Bool) : 11∈marks b := by cases b <;> decide
  obtain ⟨off,all⟩:=stages_bound (cert false) (cert true) (prime false) (prime true)
    (seven _) (eleven _) (seven _) (eleven _) h hm ternary simple
  rw [available_count false,available_count true] at all
  change 253*(∑p∈m.primeFactors,stages p (m.factorization p)) ≤ 4973 at all
  exact ⟨off,by omega⟩
theorem height28 {m : ℕ} (no3 : ¬3∣m) (sum : (∑p∈m.primeFactors,stages p (m.factorization p))≤19)
    {p : ℕ} (ip : p∈m.primeFactors) :
    m.factorization p≤28 ∧ (p%3=1 → m.factorization p≤19) := by
  have off : ¬3∣p := fun dv=>no3 (dv.trans (Nat.dvd_of_mem_primeFactors ip))
  have cost:=(single_le_sum (f:=fun q=>stages q (m.factorization q)) (fun _ _=>Nat.zero_le _) ip).trans sum
  have count := count_le (e:=m.factorization p) off
  rw [lower_count] at count
  split_ifs at count <;> constructor <;> omega

theorem finite_size {m N : ℕ} (no3 : ¬3∣m) (sum : (∑p∈m.primeFactors,stages p (m.factorization p))≤N) :
    m.primeFactorsList.length≤2*N ∧ m.primeFactors.card≤N := by
  have point (p : ℕ) (ip : p∈m.primeFactors) :
      m.factorization p≤2*stages p (m.factorization p) ∧ 1 ≤ stages p (m.factorization p) := by
    have off : ¬3∣p := fun dv=>no3 (dv.trans (Nat.dvd_of_mem_primeFactors ip))
    have v:=count_le (e:=m.factorization p) off
    have pos := Finsupp.mem_support_iff.mp (show p∈m.factorization.support from ip)
    rw [lower_count] at v
    split_ifs at v <;> constructor <;> omega
  have all:=sum_le_sum (fun p ip=>(point p ip).1)
  rw [←mul_sum] at all
  have len : m.primeFactorsList.length=∑p∈m.primeFactors,m.factorization p := by
    rw [←ArithmeticFunction.cardFactors_apply,ArithmeticFunction.cardFactors_eq_sum_factorization]
    rfl
  have card:=sum_le_sum (fun p ip=>(point p ip).2)
  simp only [sum_const,smul_eq_mul,mul_one] at card
  exact ⟨len ▸ all.trans (Nat.mul_le_mul_left 2 sum),card.trans sum⟩

/-- Concrete finite bound for actual unitary perfect numbers on the
middle branch, without a lower bound on their smallest ordinary factor. -/
theorem unitary_size {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only3 : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (hm : Odd m)
    (hbin : padicValNat 2 n=8*m) (he : n.factorization 3=764) :
    m.primeFactorsList.length≤38 ∧ m.primeFactors.card≤19 ∧
      ∀p∈m.primeFactors,m.factorization p≤28 ∧ (p%3=1 → m.factorization p≤19) := by
  obtain ⟨W,h,three,simple⟩:=unitary_model hn only3 hm hbin (by rw [he])
  rw [he] at three simple
  obtain ⟨off,cap⟩:=stages19 h hm three simple
  have both:=finite_size off cap
  exact ⟨both.1,both.2,fun _ hp=>height28 off cap hp⟩

theorem marking_size {T : (ℕ→ℕ)→ℕ→ℕ→ℕ→ℕ}
    (rules : ∀g b c, T g b c 2=b ∧ T g b c 3=c ∧
      (∀x y:ℕ,x≠0 → y≠0 → T g b c (x*y)=T g b c x+T g b c y) ∧
      (∀p:ℕ,p.Prime → 3<p → T g b c p=g p+T g b c (p+1)))
    {m : ℕ} (hm : Odd m)
    (fits : ∀(g:ℕ→ℕ) (B c:ℕ),(∀p,B<p → g p=0) →
      T g 0 c ((256^m+1)*(1+3^764))≤764*c+∑p∈range (B+1),g p) :
    m.primeFactorsList.length≤38 ∧ m.primeFactors.card≤19 ∧
      ∀p∈m.primeFactors,m.factorization p≤28 ∧ (p%3=1 → m.factorization p≤19) := by
  obtain ⟨W,h,three,simple⟩:=marking_model rules hm (by decide : 764%8=4) fits
  obtain ⟨off,cap⟩:=stages19 h hm three simple
  have both:=finite_size off cap
  exact ⟨both.1,both.2,fun _ hp=>height28 off cap hp⟩

end FiniteMiddle
#print axioms FiniteMiddle.unitary_size
#print axioms FiniteMiddle.marking_size
