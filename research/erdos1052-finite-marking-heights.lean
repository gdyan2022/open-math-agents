import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2
import Mathlib


/-!

In the exponent-764 branch, reserving a positive contribution from (3^764+1)/82
gives a joint family of at most 30 eligible divisors. Including the eligible
prime powers, the total number of prime factors of the odd index m, counted
with multiplicity, is at most 17, 11, or 7 when there are respectively two,
three, or four distinct prime factors. The limits hold for the unitary-perfect
hypotheses and the finite marking model.

All squarefree divisors of m and all divisors p^a q^b with distinct primes and
a,b positive belong to one family of at most 31 eligible cyclotomic indices.
The intersection for each unordered pair consists of pq. The prime-power
exponents thus obey a single bound summed over all pairs. The variable-base
cyclotomic estimates use the normalized expansion and endpoint estimates of
@sobrien032 (0ecd33a93f). Their reduction #75363 also treats a general binary
exponent. For the fixed exponent studied here, a block without a rare marked
prime has ternary weight at least 53, which supplies the counting bound.
For an odd m passing every finite marking test at that index in the exponent-764 branch,
m has at most 27 prime factors with multiplicity and at most four distinct prime factors.
With exactly three distinct primes the total multiplicity is at most 14. With four it is at most 9.
Each exponent is at most 27, or 18 for a prime that is 1 modulo 3. Both conclusions
also apply to an actual unitary perfect number with binary valuation 8m, for which 3 is
the only repeated odd prime and has exponent 764. The proof inventories all primes with
2,3-smooth successor up to ten million across disjoint prime-power layers. It also charges
every squarefree-index cyclotomic factor of 256^m+1 to a common budget.
The normalized cyclotomic estimates and the comparison with a pure Mersenne forest
adapt @sobrien032 (0ecd33a93f) to base 256, with a sharper upper window and composite
exceptional exponent 9. @Pixelstorm44 (6a4e367ae9) counted cyclotomic factors of a
squarefree seed in another branch. The odd-index factorization also occurs in
@jacklarmer's work as credited by @VestigeClub.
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



/- A shared finite set of smooth leaves for the ternary-weight-761 branch.
The excess-gap inequality and the pure Mersenne tail are due to @drdedge (#47497);
the collapse onto smooth leaves is @adammcarter's master bound (#1834). -/

namespace SharedLeafInventory
open Finset SevenFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def excess (p : ℕ) : ℚ := 2/((p:ℚ)-1)
def delta : ℚ := 2085/1000000

def allSmooth : Finset ℕ := {5,7,11,17,23,31,47,53,71,107,127,191,383,431,647,863,971,1151,2591,4373,6143,6911,8191,8747,13121,15551,23327,27647,62207,73727,131071,139967,165887,294911,314927,442367,472391,497663,524287,786431,995327,1062881,2519423}

theorem small_complete {p : ℕ} (prime : p.Prime) (eligible : 5≤p) (bound : p≤10000000)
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
  have lx : x<24 := by
    by_contra! no
    have l:=Nat.pow_le_pow_right (by decide : 0<2) no
    have one := Nat.le_mul_of_pos_right (2^x) (by positivity : 0<3^y)
    omega
  have ly : y<15 := by
    by_contra! no
    have l:=Nat.pow_le_pow_right (by decide : 0<3) no
    have one := Nat.le_mul_of_pos_left (3^y) (by positivity : 0<2^x)
    omega
  let divisors : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,43,47,53,61,71,73,79,107,113,131,137,191,197,379,421,431,439,523,1063,1151,1367,2591}
  have proper : ∀d∈divisors, 1<d := by decide +kernel
  have table : ∀ (u : Fin 24) (v : Fin 15), let z:=2^u.val*3^v.val-1
      z≤10000000 → 5≤z → z∈allSmooth ∨ ∃d∈divisors, d∣z ∧ d<z := by decide +kernel
  have out := table ⟨x,lx⟩ ⟨y,ly⟩
  dsimp only at out
  rw [eq] at out
  rcases out bound eligible with mem | ⟨d,dm,dv,lt⟩
  · exact mem
  · rcases (Nat.dvd_prime prime).mp dv with one|same
    · have := proper d dm; omega
    · omega


def early : Finset ℕ := {5,7,11,17,23,31,47,53,71,107,127,191,383,431}
def middle : Finset ℕ := {647,863,971,1151,2591,4373,6143,6911,8191,8747,13121,15551,23327,27647,62207,73727,131071,139967,165887,294911,314927,442367,472391,497663,524287,786431,995327,1062881,2519423}

theorem inventory_cap : (∑p∈middle,excess p) + (4/9999999)*761 < 6*delta := by decide +kernel

theorem discrete {d k t c G : ℕ} (hd : 8≤d) (hc : 2≤c) (lc : c<253)
    (eqn : (2^d+1)*G=2^d*2^k+1) (mass : G≤2^t*3^c) :
    delta ≤ 1 - (G:ℚ)/(2^t*3^c:ℕ) := by
  have numeric : ∀ (i : Fin 253), (2 ≤ i.val) →
      257*3^i.val≤256*2^(Nat.log2 (3^i.val)+1) ∧
      1000000*2^(Nat.log2 (3^i.val)) ≤ 997915*3^i.val := by decide +kernel
  obtain ⟨below,above⟩:=numeric ⟨c,lc⟩ hc
  have D : 256≤2^d := Nat.pow_le_pow_right (by decide : 0<2) hd
  have gy : G≤2^k := by nlinarith only [eqn,D]
  have diff := Nat.sub_add_cancel gy
  have shift : 2^d*(2^k-G)+1=G := by nlinarith only [eqn,congrArg (2^d*·) diff]
  have close : 256*2^k<257*G := by
    have q := Nat.mul_le_mul_right (2^k-G) D
    omega
  let j:= Nat.log2 (3^c)
  have index : k≤t+j := by
    by_contra! no
    have pow := Nat.pow_le_pow_right (by decide : 0<2) (show t+(j+1)≤k by omega)
    rw [pow_add] at pow
    have a := Nat.mul_le_mul_left (2^t) below
    have b := Nat.mul_le_mul_left 256 pow
    change _ ≤ 2^t * (256*2^(j+1)) at a
    nlinarith only [close,a,b,Nat.mul_le_mul_left 257 mass]
  have gg:=gy.trans (Nat.pow_le_pow_right (by decide : 0<2) index)
  rw [pow_add] at gg
  have full : 1000000*G≤997915*(2^t*3^c) := by
    have a:=Nat.mul_le_mul_left (2^t) above
    change _ * (1000000*2^j) ≤ _ at a
    nlinarith only [a,Nat.mul_le_mul_left 1000000 gg]
  have rat : (1000000:ℚ)*G≤997915*((2^t*3^c:ℕ):ℚ) := by exact_mod_cast full
  have pos : (0:ℚ)<(2^t*3^c:ℕ) := by positivity
  have l:=(div_le_iff₀ pos).mpr (show (G:ℚ)≤(997915/1000000)*((2^t*3^c:ℕ):ℚ) by linarith)
  unfold delta
  linarith

theorem component {G t c : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ 5≤p)
    (balance : G*(∏p∈P,(p+1))=(2^t*3^c)*(∏p∈P,p))
    (off : ∀p∈P,p∉early) (hc : 2≤c) :
    1-(G:ℚ)/(2^t*3^c:ℕ) ≤ (∑q∈P ∩ middle,excess q) + 4/9999999*c := by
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
  have low (p : ℕ) (hp:p∈P) : 1+1/(p:ℚ)≤(fun q:ℕ=>((q:ℚ)+1)/(q-1)) p := by
    have pl : (5:ℚ)≤p := by exact_mod_cast (pr p hp).2
    dsimp
    apply (le_div_iff₀ (by linarith)).mpr
    field_simp [show (p:ℚ)≠0 by linarith]
    nlinarith
  obtain ⟨L,sub,leaf,cap⟩ := master_gen (m:=0)
    (fun p hp=> ⟨(pr p hp).1,by have := (pr p hp).2;omega⟩) only zp eq (fun q:ℕ=>((q:ℚ)+1)/(q-1))
    (fun p hp=>⟨low p hp,le_rfl⟩) (fun _ _ _ _ _ _ hh=>False.elim (hh rfl))
  have sm (p : ℕ) (hp:p∈L) : (∀r:ℕ,r.Prime → r∣p+1 → r=2 ∨ r=3) := by
    intro r rp rd
    by_cases r2 : r=2
    · exact Or.inl r2
    · simpa using leaf p hp r rp r2 rd
  let H := L.filter (fun q=>3∣q+1)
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

  let w:=fun q:ℕ=>((q:ℚ)+1)/(q-1)
  have positive (q : ℕ) (hq:q∈L) : (2:ℚ)≤q := by exact_mod_cast (pr q (sub hq)).1.two_le
  have wt (q) (hq:q∈L) : 1≤w q := by
    have u:=low q (sub hq)
    dsimp [w] at *
    linarith [show 0≤1/(q:ℚ) by positivity]
  have rhs : 1≤((G:ℚ)/Z)*(∏q∈L,w q) := by
    norm_num [w, Finset.prod_div_distrib] at cap ⊢
    linarith only [cap]
  have deficit:=gap_of_prod wt (show (0:ℚ)≤(G:ℚ)/Z by positivity) rhs
  have equiv (q : ℕ) (hq:q∈L) : w q-1=excess q := by
    have h:=positive q hq
    dsimp [w,excess]; field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  rw [sum_congr rfl equiv] at deficit
  let near:=L.filter (fun q=>q≤10000000)
  let far:=L.filter (fun q=>¬q≤10000000)
  let mixed:=far.filter (fun q=>3∣q+1)
  let pure:=far.filter (fun q=>¬3∣q+1)
  have nearSub : near ⊆ P ∩ middle := by
    intro q hq
    obtain ⟨mem,size⟩:=mem_filter.mp hq
    have h:=small_complete (pr q (sub mem)).1 (pr q (sub mem)).2 size (fun r hr=>
      sm q mem r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr))
    have cert: ∀p∈allSmooth,p∉early → p∈middle := by decide +kernel
    exact mem_inter.mpr ⟨sub mem,cert q h (off q (sub mem))⟩
  have nearBound : (∑q∈near,excess q)≤∑q∈P ∩ middle,excess q := by
    apply sum_le_sum_of_subset_of_nonneg nearSub
    intro q hq _
    have l : (2:ℚ)≤q := by exact_mod_cast (pr q (mem_inter.mp hq).1).1.two_le
    exact div_nonneg (by norm_num) (by linarith)
  have subH : mixed ⊆ H := fun q hq=>by
    obtain ⟨fm,md⟩:=mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp fm).1,md⟩
  have mixBound : (∑q∈mixed,excess q)≤2/9999999*(c:ℚ) := by
    have p : (∑q∈mixed,excess q)≤∑_q∈mixed,(2/9999999:ℚ) := by
      apply sum_le_sum
      intro q hq
      have f := (mem_filter.mp (mem_filter.mp hq).1).2
      have x : (10000000:ℚ)<q := by exact_mod_cast (lt_of_not_ge f)
      dsimp [excess]
      apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
      linarith
    have n : (mixed.card:ℚ)≤c := by exact_mod_cast ((card_le_card subH).trans hcard)
    simpa [mul_comm] using p.trans (by simpa using (mul_le_mul_of_nonneg_right n (by norm_num : (0:ℚ)≤2/9999999)))
  have pureBound : (∑q∈pure,excess q)≤4/9999999 := by
    have pureForm (q) (hq:q∈pure) : ∃j:ℕ,24≤j ∧ j%2=1 ∧ q+1=2^j := by
      obtain ⟨fm,no⟩:=mem_filter.mp hq
      obtain ⟨m,large⟩:=mem_filter.mp fm
      let j:=(q+1).primeFactorsList.length
      have eq : q+1=2^j := by
        apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero q)
        intro r rp rd
        exact (sm q m r rp rd).resolve_right (fun e=>no (e ▸ rd))
      have minj : 24≤j := by
        by_contra! n
        have l:=Nat.pow_le_pow_right (by decide : 0<2) (show j≤23 by omega)
        omega
      have prime := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=j) (by omega)
        (show Nat.Prime (2^j-1) by rw [←eq]; simpa using (pr q (sub m)).1)).2
      exact ⟨j,minj,prime.mod_two_eq_one_iff_ne_two.mpr (by omega),eq⟩
    exact (mersenne_excess_sum (by decide : 2≤24) pureForm).trans (by norm_num)
  have s1 := sum_filter_add_sum_filter_not L (fun q=>q≤10000000) excess
  have s2 := sum_filter_add_sum_filter_not far (fun q=>3∣q+1) excess
  change (∑q∈near,excess q)+(∑q∈far,excess q)=_ at s1
  change (∑q∈mixed,excess q)+(∑q∈pure,excess q)=_ at s2
  have cr : (2:ℚ)≤c := by exact_mod_cast hc
  change 1-(G:ℚ)/Z ≤ _
  linarith only [deficit,s1,s2,nearBound,mixBound,pureBound,cr]

theorem inventory {G k d t c : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 5≤p)
    (balance : G*(∏p∈P,(p+1))=(2^t*3^c)*(∏p∈P,p)) (off : ∀p∈P,p∉early)
    (hd : 8≤d) (hc : 2≤c) (lc : c<253) (eqn : (2^d+1)*G=2^d*2^k+1)
    (mass : G≤2^t*3^c) :
    delta≤(∑q∈P ∩ middle,excess q) + 4/9999999*c :=
  (discrete hd hc lc eqn mass).trans (component pr balance off hc)

/-- Pairwise disjoint layer supports share the same finite supply of smooth primes. -/
theorem at_most_five {ι : Type*} [DecidableEq ι] {I : Finset ι} {P : ι → Finset ℕ}
    {charge : ι → ℕ} (disj : (I : Set ι).PairwiseDisjoint P)
    (budget : ∑i∈I,charge i ≤ 761)
    (each : ∀i∈I,delta≤(∑q∈P i ∩ middle,excess q)+4/9999999*charge i) :
    I.card≤5 := by
  classical
  let pool:=fun i=>P i ∩ middle
  have disjoint : (I : Set ι).PairwiseDisjoint pool := by
    intro i hi j hj ij
    exact (disj hi hj ij).mono (inter_subset_left) (inter_subset_left)
  have inside : I.biUnion pool ⊆ middle := by
    intro q hq
    obtain ⟨i,_,mem⟩:=mem_biUnion.mp hq
    exact (mem_inter.mp mem).2
  have pos : ∀q∈middle,(0:ℚ)≤excess q := by decide +kernel
  have med : (∑i∈I, ∑q∈pool i,excess q) ≤ ∑q∈middle,excess q := by
    rw [←sum_biUnion disjoint]
    exact sum_le_sum_of_subset_of_nonneg inside (fun q hq _=>pos q hq)
  have tot := sum_le_sum each
  have rb : (∑i∈I,(charge i:ℚ))≤761 := by exact_mod_cast budget
  change (∑_i∈I,delta) ≤ ∑i∈I,((∑q∈pool i,excess q)+4/9999999*(charge i:ℚ)) at tot
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, ←mul_sum] at tot
  have boundary := inventory_cap
  by_contra! no
  have count : (6:ℚ)≤I.card := by exact_mod_cast (show 6≤I.card by omega)
  have comparison := mul_le_mul_of_nonneg_right count (by norm_num [delta] : 0≤delta)
  linarith only [rb,med,tot,boundary,comparison]

end SharedLeafInventory
#print axioms SharedLeafInventory.small_complete
#print axioms SharedLeafInventory.inventory_cap
#print axioms SharedLeafInventory.discrete
#print axioms SharedLeafInventory.component
#print axioms SharedLeafInventory.inventory
#print axioms SharedLeafInventory.at_most_five


/- Joint factorization of the prime-power stages at binary valuation eight times an odd index.
The normalized prime-power quotients are pairwise coprime across primes. A single multiplicative
occurrence budget therefore separates every closed stage support, including successive stages
over the same prime. -/

namespace DistinctStageInventory
open Finset FixedThreeForest OddSeed FiniteEight

abbrev Stage := Σ _p : ℕ, ℕ
def indices (m : ℕ) : Finset Stage :=
  m.primeFactors.sigma fun p=>(range (m.factorization p)).filter (fun j=>¬(8*p^j+1).Prime)
def depth (i : Stage) := 8*i.1^i.2
def factor (i : Stage) := layer (2^(depth i)) i.1

theorem indices_count (m : ℕ) : (indices m).card = ∑p∈m.primeFactors,stages p (m.factorization p) :=
  card_sigma _ _

private theorem odd_factor {m p : ℕ} (hm : Odd m) (ip : p∈m.primeFactors) : Odd p := by
  obtain ⟨k,eq⟩:=Nat.dvd_of_mem_primeFactors ip
  exact (Nat.odd_mul.mp (eq ▸ hm)).1

private theorem telescope (p v : ℕ) (po : Odd p) :
    (∏j∈range v,factor ⟨p,j⟩) = layer 256 (p^v) := by
  induction v with
  | zero => simp [layer]
  | succ v ih =>
    rw [prod_range_succ,ih]
    let a:=p^v
    have base : 2^(depth ⟨p,v⟩)=256^a := by change 2^(8*a)=_; rw [pow_mul]; rfl
    have e:=layer_eq (256^a) po
    have f:=layer_eq 256 (po.pow (n:=v))
    have g:=layer_eq 256 (po.pow (n:=v+1))
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<257)
    calc
      257*(layer 256 (p^v)*factor ⟨p,v⟩)
          = (256^a+1)*layer (256^a) p := by rw [←mul_assoc]; unfold factor; rw [base]; exact congrArg (·*_) f
      _ = (256^a)^p+1 := e
      _ = 257*layer 256 (p^(v+1)) := by simpa only [pow_succ p v,pow_mul,a] using g.symm

theorem product_dvd {m : ℕ} (hm : Odd m) : (∏i∈indices m,factor i) ∣ layer 256 m := by
  classical
  let K:=m.primeFactors
  let f (p : ℕ):=layer 256 (p^m.factorization p)
  have aux (S : Finset ℕ) (sub : S⊆K) : (∏p∈S,f p) ∣ layer 256 m := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert p S off ih =>
      have ip := sub (mem_insert_self p S)
      have inc : S⊆K := fun q hq=>sub (mem_insert_of_mem hq)
      have cop : (f p).Coprime (∏q∈S,f q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q iq
        apply coprime_layers 256 (odd_factor hm ip).pow (odd_factor hm (inc iq)).pow
        exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ip) (Nat.prime_of_mem_primeFactors (inc iq))).mpr
          (fun eq=>off (eq ▸ iq))).pow _ _
      rw [prod_insert off]
      exact cop.mul_dvd_of_dvd_of_dvd (layer_dvd 256 hm (Nat.ordProj_dvd m p)) (ih inc)
  apply Dvd.dvd.trans _ (aux K (fun _ h=>h))
  rw [indices,prod_sigma]
  apply prod_dvd_prod_of_dvd _ _
  intro p ip
  dsimp only [f]
  rw [←telescope p _ (odd_factor hm ip)]
  exact prod_dvd_prod_of_subset _ _ _ (filter_subset ..)

theorem parts {m : ℕ} (hm : Odd m) {i : Stage} (hi : i∈indices m) :
    0<factor i ∧ 8≤depth i ∧ depth i≤depth i*(i.1-1) ∧ ¬(depth i+1).Prime ∧
    (2^(depth i)+1)*factor i=2^(depth i)*2^(depth i*(i.1-1))+1 := by
  obtain ⟨ip,jp⟩:=mem_sigma.mp hi
  have po:=odd_factor hm ip
  have p2:=(Nat.prime_of_mem_primeFactors ip).two_le
  have dp : 0 < i.1^i.2 := Nat.pow_pos (by omega)
  refine ⟨layer_pos _ po,by unfold depth; omega,?_,(mem_filter.mp jp).2,?_⟩
  · simpa using Nat.mul_le_mul_left (depth i) (show 1 ≤ i.1-1 by omega)
  · have beta : depth i+depth i*(i.1-1)=depth i*i.1 := by
      calc _ = depth i*(1+(i.1-1)) := by ring
           _ = _ := by congr 1; omega
    rw [←pow_add,beta,pow_mul]; exact layer_eq _ po

theorem usage {m : ℕ} (hm : Odd m) {W} (h : Rules W) (b : ℕ) :
    (∑i∈indices m,W b (factor i))≤W b (layer 256 m) := by
  let I:=indices m
  have aux (S : Finset Stage) (sub : S⊆I) : W b (∏i∈S,factor i)=∑i∈S,W b (factor i) := by
    induction S using Finset.induction_on with
    | empty => have one:=h.mult b 1 1 (by decide) (by decide); simp at one ⊢; exact one
    | insert i S off ih =>
      have ip := sub (mem_insert_self i S)
      have inc : S⊆I := fun j hj=>sub (mem_insert_of_mem hj)
      rw [prod_insert off,sum_insert off,h.mult b _ _ (parts hm ip).1.ne'
        (prod_pos fun j hj=>(parts hm (inc hj)).1).ne',ih inc]
  rw [←aux I (fun _ hi=>hi)]
  exact weight_mono h b (layer_pos 256 hm).ne' (product_dvd hm)

theorem closed {W} (h : Rules W) {g : ℕ} (pos : 0<g)
    (simple : ∀p,p.Prime → 5≤p → W p g≤1) :
    ∃P : Finset ℕ, (∀p∈P,p.Prime ∧ 5≤p ∧ 0<W p g) ∧
      g*(∏p∈P,(p+1))=(2^(W 2 g)*3^(W 3 g))*(∏p∈P,p) := by
  obtain ⟨L,hL,cnt,bal⟩:=occurrence_list h g pos
  have nd : L.Nodup := List.nodup_iff_count_le_one.mpr (fun p=>by
    by_cases hp : p∈L
    · obtain ⟨pr,lb⟩:=hL p hp
      rw [cnt p pr lb]; exact simple p pr lb
    · simp [List.count_eq_zero_of_not_mem hp])
  refine ⟨L.toFinset,?_,?_⟩
  · intro p hp
    have mem := List.mem_toFinset.mp hp
    obtain ⟨pr,lb⟩ := hL p mem
    exact ⟨pr,lb,(cnt p pr lb) ▸ (List.count_pos_iff.mpr mem)⟩
  · rw [List.prod_toFinset _ nd,List.prod_toFinset _ nd]
    simpa using bal

theorem supporters {m : ℕ} (hm : Odd m) {W} (h : Rules W)
    (simple : ∀p,p.Prime → 5≤p → W p (layer 256 m)≤1) :
    ∃ P : Stage → Finset ℕ, ((indices m : Finset Stage) : Set Stage).PairwiseDisjoint P ∧
      ∀i∈indices m, (∀p∈P i,p.Prime ∧ 5≤p ∧ 0<W p (factor i)) ∧
      factor i*(∏p∈P i,(p+1))=(2^(W 2 (factor i))*3^(W 3 (factor i)))*(∏p∈P i,p) := by
  classical
  have one (i) (hi:i∈indices m) (p:ℕ) (pr:p.Prime) (lb:5≤p) : W p (factor i)≤1 :=
    ((single_le_sum (f:=fun j=>W p (factor j)) (fun _ _=>Nat.zero_le _) hi).trans (usage hm h p)).trans (simple p pr lb)
  have existence (i) (hi : i∈indices m) := closed h (parts hm hi).1 (one i hi)
  choose! P data using existence
  refine ⟨P,?_,data⟩
  intro i hi j hj ij
  apply disjoint_left.mpr
  intro p pi pj
  obtain ⟨pr,lb,m1⟩ := (data i hi).1 p pi
  have m2 := ((data j hj).1 p pj).2.2
  have pair : ({i,j}:Finset Stage) ⊆ indices m := fun k hk=>by
    rcases mem_insert.mp hk with rfl|sj
    · exact hi
    · exact mem_singleton.mp sj ▸ hj
  have cap:=((sum_le_sum_of_subset_of_nonneg (f:=fun k=>W p (factor k)) pair (fun _ _ _=>Nat.zero_le _)).trans
    (usage hm h p)).trans (simple p pr lb)
  rw [sum_insert (by simpa using ij),sum_singleton] at cap
  omega

theorem count18 {m : ℕ} (hm : Odd m) {W} (h : Rules W)
    (ternary : W 3 (layer 256 m)≤761)
    (simple : ∀p,p.Prime → 5≤p → W p (layer 256 m)≤1)
    (seven : W 7 (layer 256 m)=0) (eleven : W 11 (layer 256 m)=0) :
    (∑p∈m.primeFactors,stages p (m.factorization p))≤18 := by
  classical
  let I:=indices m
  let c:=fun i=>W 3 (factor i)
  have budget : (∑i∈I,c i)≤761 := (usage hm h 3).trans ternary
  obtain ⟨P,disj,dat⟩:=supporters hm h simple
  have small (i) (hi:i∈I) (p) : W p (factor i)≤W p (layer 256 m) :=
    (single_le_sum (f:=fun j=>W p (factor j)) (fun _ _=>Nat.zero_le _) hi).trans (usage hm h p)
  have pos (i) (hi:i∈I) : 2≤c i := by
    obtain ⟨_,hd,dk,comp,eq⟩:=parts hm hi
    exact composite_cost h (by omega) dk eq (fun p pr lb=>(small i hi p).trans (simple p pr lb))
      (by have := small i hi 7; omega) comp
  let early:=SharedLeafInventory.early
  let A:=I.filter (fun i=>(P i ∩ early).Nonempty)
  let R:=I.filter (fun i=>¬(P i ∩ early).Nonempty)
  let B:=R.filter (fun i=>c i<253)
  let C:=R.filter (fun i=>¬c i<253)
  have ah (i) (ha:i∈A) : ∃q:ℕ,q∈P i ∧ q∈(early.erase 7).erase 11 := by
    obtain ⟨hi,⟨q,hm⟩⟩:=mem_filter.mp ha
    obtain ⟨pi,into⟩:=mem_inter.mp hm
    have seen := ((dat i hi).1 q pi).2.2
    have bound := small i hi q
    have n7 : q≠7 := by rintro rfl; omega
    have n11 : q≠11 := by rintro rfl; omega
    exact ⟨q,pi,mem_erase.mpr ⟨n11,mem_erase.mpr ⟨n7,into⟩⟩⟩
  choose! mark inP into using ah
  have al : A.card≤12 := by
    have k:=card_le_card_of_injOn (s:=A) (t:=(early.erase 7).erase 11) mark into (by
      intro i hi j hj eq
      by_contra ne
      exact (disjoint_left.mp (disj (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne)) (inP i hi) (eq ▸ inP j hj))
    exact k.trans_eq (by decide +kernel)
  have off (i) (ri:i∈R) : ∀q∈P i,q∉early :=
    fun q pq eq=>(mem_filter.mp ri).2 ⟨q,mem_inter.mpr ⟨pq,eq⟩⟩
  have left (i) (ri:i∈R) : 53≤c i := by
    have hi: i∈I := (mem_filter.mp ri).1
    obtain ⟨gp,hd,_,_,eq⟩:=parts hm hi
    obtain ⟨pr,bal⟩:=dat i hi
    exact ScarceMillion.charge_floor false gp (fun q hq=>⟨(pr q hq).1,(pr q hq).2.1⟩)
      bal (off i ri) hd eq (mass_ge h gp) (by have := pos i hi; omega)
  have Bs : B⊆I := (filter_subset ..).trans (filter_subset ..)
  have bl : B.card≤5 := by
    apply SharedLeafInventory.at_most_five (P:=P) (charge:=c)
      (fun i hi j hj ne=>disj (Bs hi) (Bs hj) ne)
      ((sum_le_sum_of_subset_of_nonneg Bs (fun _ _ _=>Nat.zero_le _)).trans budget)
    intro i bi
    obtain ⟨ri,lc⟩:=mem_filter.mp bi
    obtain ⟨gp,hd,_,_,eq⟩:=parts hm (Bs bi)
    obtain ⟨pr,bal⟩:=dat i (Bs bi)
    exact SharedLeafInventory.inventory (fun q hq=>⟨(pr q hq).1,(pr q hq).2.1⟩) bal (off i ri)
      hd (pos i (Bs bi)) lc eq (mass_ge h gp)
  have cost {S : Finset Stage} {v:ℕ} (lb : ∀i∈S,v≤c i) : v*S.card≤∑i∈S,c i := by
    simpa [Nat.mul_comm] using sum_le_sum lb
  have a:=cost (S:=A) (fun i hi=>pos i (mem_filter.mp hi).1)
  have b:=cost (S:=B) (fun i hi=>left i (mem_filter.mp hi).1)
  have cc:=cost (S:=C) (v:=253) (fun _ hi=>le_of_not_gt (mem_filter.mp hi).2)
  have sr := sum_filter_add_sum_filter_not I (fun i=>(P i ∩ early).Nonempty) c
  have st := sum_filter_add_sum_filter_not R (fun i=>c i<253) c
  have cr := card_filter_add_card_filter_not (s:=I) (p:=fun i=>(P i ∩ early).Nonempty)
  have ct := card_filter_add_card_filter_not (s:=R) (p:=fun i=>c i<253)
  change (∑i∈A,c i)+(∑i∈R,c i)=_ at sr
  change (∑i∈B,c i)+(∑i∈C,c i)=_ at st
  change A.card+R.card=I.card at cr
  change B.card+C.card=R.card at ct
  rw [←indices_count]; change I.card≤18
  omega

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

set_option maxRecDepth 2000 in
private theorem root_eleven {W} (h : Rules W) : 1≤W 11 257 := by
  have own:=h.shift 11 11 (by decide) (by decide)
  have core:=h.shift 11 43 (by decide) (by decide)
  have through:=h.shift 11 257 (by decide) (by decide)
  have a:=weight_mono h 11 (by decide : 44≠0) (by decide : 11∣44)
  have b:=weight_mono h 11 (by decide : 258≠0) (by decide : 43∣258)
  norm_num at own core through
  omega

theorem stages18 {m : ℕ} (hm : Odd m) {W} (h : Rules W)
    (ternary : W 3 (256^m+1)+W 3 (3^764+1)≤764)
    (simple : ∀p,p.Prime → 5≤p → W p (256^m+1)+W p (3^764+1)≤1) :
    ¬3∣m ∧ (∑p∈m.primeFactors,stages p (m.factorization p))≤18 := by
  have seed := seed_weight h
  obtain ⟨tr,sv⟩:=seed_marks h (e:=764) (by decide)
  have same (p : ℕ) : W p (256^m+1)=W p 257 + W p (layer 256 m) := by
    rw [←layer_eq 256 hm,h.mult _ _ _ (by decide) (layer_pos 256 hm).ne']
  have gp (p : ℕ) (pr:p.Prime) (lb:5≤p) : W p (layer 256 m)≤1 := by
    have := simple p pr lb
    rw [same] at this
    omega
  have s7 := simple 7 (by decide) (by decide)
  have z7 : W 7 (256^m+1)=0 := by omega
  have z11 := simple 11 (by decide) (by decide)
  have mark:=root_eleven h
  have count:=count18 hm h (by rw [same] at ternary; omega) gp
    (by rw [same] at z7; omega) (by rw [same] at z11; omega)
  exact ⟨not_three h hm z7,count⟩

theorem size {m : ℕ} (off : ¬3∣m) (cap : (∑p∈m.primeFactors,stages p (m.factorization p))≤18) :
    m.primeFactorsList.length≤36 ∧ m.primeFactors.card≤18 ∧
      ∀p∈m.primeFactors,m.factorization p≤27 ∧ (p%3=1 → m.factorization p≤18) := by
  obtain ⟨a,b⟩:=FiniteMiddle.finite_size off cap
  refine ⟨a,b,?_⟩
  intro p ip
  have clean : ¬3∣p := fun d=>off (d.trans (Nat.dvd_of_mem_primeFactors ip))
  have cost:=(single_le_sum (f:=fun q=>stages q (m.factorization q)) (fun _ _=>Nat.zero_le _) ip).trans cap
  have count:=count_le (e:=m.factorization p) clean
  rw [lower_count] at count
  split_ifs at count <;> constructor <;> omega

theorem unitary_size {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only3 : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (hm : Odd m)
    (hbin : padicValNat 2 n=8*m) (he : n.factorization 3=764) :
    m.primeFactorsList.length≤36 ∧ m.primeFactors.card≤18 ∧
      ∀p∈m.primeFactors,m.factorization p≤27 ∧ (p%3=1 → m.factorization p≤18) := by
  obtain ⟨W,h,three,simple⟩:=unitary_model hn only3 hm hbin (by rw [he])
  rw [he] at three simple
  obtain ⟨off,cap⟩:=stages18 hm h three simple
  exact size off cap

theorem marking_size {T : (ℕ→ℕ)→ℕ→ℕ→ℕ→ℕ}
    (rules : ∀g b c, T g b c 2=b ∧ T g b c 3=c ∧
      (∀x y:ℕ,x≠0 → y≠0 → T g b c (x*y)=T g b c x+T g b c y) ∧
      (∀p:ℕ,p.Prime → 3<p → T g b c p=g p+T g b c (p+1)))
    {m : ℕ} (hm : Odd m)
    (fits : ∀(g:ℕ→ℕ) (B c:ℕ),(∀p,B<p → g p=0) →
      T g 0 c ((256^m+1)*(1+3^764))≤764*c+∑p∈range (B+1),g p) :
    m.primeFactorsList.length≤36 ∧ m.primeFactors.card≤18 ∧
      ∀p∈m.primeFactors,m.factorization p≤27 ∧ (p%3=1 → m.factorization p≤18) := by
  obtain ⟨W,h,three,simple⟩:=marking_model rules hm (by decide : 764%8=4) fits
  obtain ⟨off,cap⟩:=stages18 hm h three simple
  exact size off cap


end DistinctStageInventory
#print axioms DistinctStageInventory.product_dvd
#print axioms DistinctStageInventory.usage
#print axioms DistinctStageInventory.supporters
#print axioms DistinctStageInventory.count18
#print axioms DistinctStageInventory.stages18
#print axioms DistinctStageInventory.unitary_size
#print axioms DistinctStageInventory.marking_size

/- The normalized squarefree cyclotomic estimates, Mersenne endpoint and
pure-component contradiction are adapted from @sobrien032 (0ecd33a93f).
The fixed base 256 needs a tighter upper ratio on the positive side.
Its consecutive Mersenne exponent 9 is composite, so absence of a flat
squarefree block follows without the odd-exponent assumption in that source. -/
namespace SquareIndexRange
open Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen one_add_le_B two_pow_of_no_odd_prime)
private theorem quadruple_tail (L : Finset ℕ) (a : ℕ) (ha : 4 ≤ a)
    (minimum : ∀ q ∈ L, a ≤ q) (gap : ∀ q ∈ L, ∀ s ∈ L, q < s → 4*q+3 ≤ s) :
    (∏ q ∈ L, ((q:ℚ)+1)/((q:ℚ)-1)) ≤ ((a:ℚ)+1)/((a:ℚ)-2) := by
  induction L using Finset.strongInductionOn generalizing a with
  | _ L ih =>
    have ha' : (4:ℚ) ≤ a := by exact_mod_cast ha
    rcases L.eq_empty_or_nonempty with rfl | hn
    · simp only [prod_empty,le_div_iff₀ (by linarith : (0:ℚ) < a-2)]
      linarith
    let m := L.min' hn
    have hm := L.min'_mem hn
    have ham := minimum m hm
    have hm' : (a:ℚ) ≤ m := by exact_mod_cast ham
    have big : 4 ≤ 4*m+3 := by omega
    have tail := ih (L.erase m) (Finset.erase_ssubset hm) (4*m+3) big
      (fun q h => gap m hm q (mem_of_mem_erase h)
        (lt_of_le_of_ne (L.min'_le _ (mem_of_mem_erase h)) (ne_of_mem_erase h).symm))
      (fun q hq s hs => gap q (mem_of_mem_erase hq) s (mem_of_mem_erase hs))
    rw [←Finset.mul_prod_erase L _ hm]
    have positive : (0:ℚ) ≤ ((m:ℚ)+1)/(m-1) := div_nonneg (by linarith) (by linarith)
    calc
      _ ≤ ((m:ℚ)+1)/(m-1) * ((((4*m+3:ℕ):ℚ)+1)/(((4*m+3:ℕ):ℚ)-2)) :=
        mul_le_mul_of_nonneg_left tail positive
      _ ≤ ((m:ℚ)+1)/(m-2) := by
        push_cast
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith [sq_nonneg (m:ℚ)]
      _ ≤ ((a:ℚ)+1)/(a-2) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

private theorem component_one_factor {r u : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S,p.Prime) (bal : r*(∏ p ∈ S,(p+1))=2^u*(∏ p ∈ S,p)) {m : ℕ} (hm : m ∈ S) :
    r*(m+1) ≤ 2^u*m := by
  have comp : (∏ p ∈ S.erase m,p) ≤ ∏ p ∈ S.erase m,(p+1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have pos : 0 < ∏ p ∈ S.erase m,p := Finset.prod_pos fun p h => (pr p (mem_of_mem_erase h)).pos
  rw [←Finset.mul_prod_erase S (fun p : ℕ => p+1) hm,←Finset.mul_prod_erase S (fun p : ℕ => p) hm] at bal
  apply Nat.le_of_mul_le_mul_right _ pos
  calc _ ≤ (r*(m+1))*(∏ p ∈ S.erase m,(p+1)) := Nat.mul_le_mul_left _ comp
       _ = _ := by simpa only [mul_assoc] using bal

/-- A charge-free isolated component forces a specific odd Mersenne index. -/
theorem zero_terminal {r u : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ 3 < p) (strict : r < 2^u)
    (bal : r*(∏ p ∈ S,(p+1))=2^u*(∏ p ∈ S,p)) :
    ∃ k : ℕ, k.Prime ∧ Odd k ∧ 2^k-1 ∈ S ∧
      2^u ≤ (2^u-r)*2^k ∧ (2^u-r)*2^k ≤ 3*2^u := by
  classical
  have p2 (p) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 := ⟨(pr p hp).1,by have := (pr p hp).2; omega⟩
  have clean : ∀ p : ℕ, p.Prime → p ∣ 2^u → p ∈ ({2} : Finset ℕ) := by
    intro p pp dv
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow dv))
  have identity : (2^0+1)*r*(∏ p ∈ S,(p+1))=2^(0+1)*(2^u)*(∏ p ∈ S,p) := by
    calc _ = 2*(r*(∏ p ∈ S,(p+1))) := by ring
         _ = _ := by rw [bal]; ring
  obtain ⟨L,sub,leaves,bound⟩ := master_gen p2 clean (by positivity) identity
    (fun q => ((q:ℚ)+1)/(q-1:ℚ)) (fun p hp => ⟨one_add_le_B (pr p hp).1.two_le,le_rfl⟩)
    (fun _ _ _ _ _ _ h => (h rfl).elim)
  have sq : (r:ℚ) < (2:ℚ)^u := by exact_mod_cast strict
  have scaled : (2:ℚ)^u ≤ r*(∏ q ∈ L,((q:ℚ)+1)/(q-1:ℚ)) := by
    norm_num only [pow_zero,div_one,one_add_one_eq_two,Nat.cast_pow,Nat.cast_ofNat] at bound
    field_simp at bound
    linarith
  have hn : L.Nonempty := by
    by_contra empty
    have eq := Finset.not_nonempty_iff_eq_empty.mp empty
    simp [eq] at scaled
    linarith
  have shape (q) (hq : q ∈ L) : ∃ k : ℕ, k.Prime ∧ Odd k ∧ q+1=2^k := by
    obtain ⟨k,hk⟩ := two_pow_of_no_odd_prime (M:=q+1) (by
      intro c pc c2 dv
      exact c2 (mem_singleton.mp (leaves q hq c pc c2 dv)))
    have eq : 2^k-1=q := by omega
    have kp : k.Prime := Nat.Prime.of_mersenne (by simpa only [mersenne,eq] using (pr q (sub hq)).1)
    refine ⟨k,kp,kp.odd_of_ne_two ?_,hk⟩
    rintro rfl
    have := (pr q (sub hq)).2
    norm_num at hk
    omega
  let m := L.min' hn
  have hm : m ∈ L := L.min'_mem hn
  have m4 : 4 ≤ m := (pr _ (sub hm)).2
  obtain ⟨k,kp,ko,mk⟩ := shape m hm
  have spread (q) (hq : q ∈ L) (s) (hs : s ∈ L) (lt : q < s) : 4*q+3 ≤ s := by
    obtain ⟨j,_,oj,ej⟩ := shape q hq
    obtain ⟨k,_,ok,ek⟩ := shape s hs
    have jk : j < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have skip : j+2 ≤ k := by obtain ⟨b,hb⟩ := oj; obtain ⟨c,hc⟩ := ok; omega
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) skip
    rw [pow_add] at power
    norm_num at power
    omega
  have tail := quadruple_tail L m m4 (fun q hq => L.min'_le _ hq) spread
  have one := component_one_factor (fun p h => (pr p h).1) bal (sub hm)
  have total := scaled.trans (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg r))
  have m4q : 4 ≤ (m:ℚ) := by exact_mod_cast m4
  rw [←mul_div_assoc,le_div_iff₀ (by linarith)] at total
  have weak : 2^u*(m-2) ≤ r*(m+1) := by
    exact_mod_cast (by simpa only [Nat.cast_sub (by omega : 2 ≤ m),Nat.cast_ofNat] using total :
      (2:ℚ)^u*((m-2:ℕ):ℚ) ≤ r*(m+1))
  have rep := Nat.sub_add_cancel strict.le
  have cutoff := Nat.sub_add_cancel (show 2 ≤ m by omega)
  have placed : 2^k-1 = m := by omega
  refine ⟨k,kp,ko,(by rw [placed]; exact sub hm),?_,?_⟩
  · rw [←mk]
    nlinarith only [one,rep,congrArg (fun z : ℕ => z*(m+1)) rep]
  · rw [←mk]
    nlinarith only [weak,rep,congrArg (fun z : ℕ => z*(m+1)) rep,congrArg (fun z : ℕ => 2^u*z) cutoff]

private theorem nat_abs_prod (S : Finset ℕ) (f : ℕ → ℤ) :
    (∏d∈S,f d).natAbs=∏d∈S,(f d).natAbs := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S old ih => rw [Finset.prod_insert old,Finset.prod_insert old,Int.natAbs_mul,ih]

/-- Möbius inversion after division by the leading monomial. -/
theorem normalized_cyclotomic {B s : ℕ} (b8 : 8≤B) (os : Odd s) :
    (((cyclotomic s ℤ).eval (-(B:ℤ))).natAbs : ℚ)/(B:ℚ)^s.totient =
      ∏ i ∈ s.divisors,(1+1/(B:ℚ)^i)^(μ (s/i)) := by
  let f := fun d : ℕ => (((cyclotomic d ℤ).eval (-(B:ℤ))).natAbs : ℚ)/(B:ℚ)^d.totient
  let g := fun d : ℕ => 1+1/(B:ℚ)^d
  have bp : 0<(B:ℚ) := by exact_mod_cast (by omega : 0<B)
  have pos {d : ℕ} (hd : 0<d) : (cyclotomic d ℤ).eval (-(B:ℤ))≠0 := by
    by_cases big : 2<d
    · exact (cyclotomic_pos big (-(B:ℤ))).ne'
    interval_cases d <;> norm_num [cyclotomic_one,cyclotomic_two] <;> omega
  have nf (d : ℕ) (hd : 0<d) : f d ≠ 0 := by
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (pos hd))) (pow_ne_zero _ bp.ne')
  have ng (d : ℕ) (_ : 0<d) : g d≠0 := by dsimp [g]; positivity
  have fac (d : ℕ) (hd : 0<d) (od : Odd d) : (∏i∈d.divisors,f i)=g d := by
    have val := congrArg (Polynomial.eval (-(B:ℤ))) (prod_cyclotomic_eq_X_pow_sub_one hd ℤ)
    simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one,od.neg_pow] at val
    have abs : (∏i∈d.divisors,((cyclotomic i ℤ).eval (-(B:ℤ))).natAbs)=B^d+1 := by
      rw [←nat_abs_prod,val,show -(B:ℤ)^d-1 = -((B:ℤ)^d+1) by ring,Int.natAbs_neg]
      exact_mod_cast (Int.natAbs_natCast (B^d+1))
    dsimp only [f,g]
    rw [Finset.prod_div_distrib,←Nat.cast_prod,abs,Finset.prod_pow_eq_pow_sum,Nat.sum_totient]
    push_cast
    field_simp
  have inv := (prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero (R:=ℚ) (s:={d : ℕ | Odd d})
    (fun _ _ hd ho => ho.of_dvd_nat hd) nf ng).mp fac s os.pos os
  rw [Nat.prod_divisorsAntidiagonal' (fun a b => g b^(μ a))] at inv
  exact inv.symm

/-- The aggregate omitted factors are controlled by the first remaining power B³. -/
private theorem product_tail (B : ℕ) (b8 : 8≤B) (E : Finset ℕ) (large : ∀ d∈E,3≤d) :
    (∏d∈E,(1+1/(B:ℚ)^d)) ≤ (((B:ℚ)^3+1)/((B:ℚ)^3-2)) := by
  classical
  let V := E.image (fun d => B^d)
  have inj := Nat.pow_right_injective (by omega : 2≤B)
  have low {d : ℕ} (dh : d∈E) := Nat.pow_le_pow_right (by omega : 0<B) (large d dh)
  have min (q : ℕ) (h : q∈V) : B^3≤q := by
    obtain ⟨d,dh,rfl⟩ := Finset.mem_image.mp h
    exact low dh
  have bp3 : 4≤B^3 := by nlinarith only [b8,Nat.mul_le_mul b8 b8,Nat.mul_le_mul (Nat.mul_le_mul b8 b8) b8]
  have gap (q : ℕ) (hq : q∈V) (r : ℕ) (hr : r∈V) (qr : q<r) : 4*q+3≤r := by
    obtain ⟨d,dh,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨e,eh,rfl⟩ := Finset.mem_image.mp hr
    have de : d<e := (Nat.pow_lt_pow_iff_right (by omega : 1<B)).mp qr
    have h := Nat.pow_le_pow_right (by omega : 0<B) (show d+1≤e by omega)
    rw [pow_succ] at h
    have hq : 4≤B^d := bp3.trans (low dh)
    nlinarith only [Nat.mul_le_mul_right (B^d) b8,h,hq]
  have cut := quadruple_tail V (B^3) bp3 min gap
  rw [Finset.prod_image (fun _ _ _ _ eq => inj eq)] at cut
  push_cast at cut
  apply le_trans _ cut
  apply Finset.prod_le_prod (fun d _ => by positivity)
  intro d dh
  have en : 4≤(B:ℚ)^d := by exact_mod_cast bp3.trans (low dh)
  rw [le_div_iff₀ (by linarith)]
  field_simp
  nlinarith

private theorem tail_numerics {b : ℚ} (hb : 8≤b) :
    1-1/b < (b/(b+1))*((b^3-2)/(b^3+1)) ∧
    (b/(b+1))*((b^3+1)/(b^3-2)) < 1-3/(4*b) ∧
    1 < ((b+1)/b)*((b^3-2)/(b^3+1)) ∧
    ((b+1)/b)*((b^3+1)/(b^3-2)) < 5/4 := by
  obtain ⟨v,hv,rfl⟩ : ∃ v : ℚ, 0≤v ∧ b=v+8 := ⟨b-8,by linarith,by ring⟩
  have bp : 0<v+8 := by positivity
  have hi : 0<(v+8)^3-2 := by
    ring_nf
    positivity
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> rw [←sub_pos] <;> ring_nf <;> positivity

/-- Every squarefree odd cyclotomic block at B≥8 lies just to one side of
its leading monomial, in two disjoint explicit intervals. -/
theorem squarefree_range {B s : ℕ} (b8 : 8≤B) (fix : B=256) (odd : Odd s) (sq : Squarefree s) :
    let X:=((cyclotomic s ℤ).eval (-(B:ℤ))).natAbs
    let M:=B^s.totient
    (M<X ∧ 100000*X<100391*M) ∨ (B*M<B*X+M ∧ 4*B*X+3*M<4*B*M) := by
  classical
  intro X M
  let b := (B:ℚ)
  let G := fun d : ℕ => 1+1/b^d
  let E := s.divisors.erase 1
  let H := (b^3+1)/(b^3-2)
  have bp : (8:ℚ)≤b := by dsimp [b]; exact_mod_cast b8
  have pos : 0<b := by linarith
  have hpos : 0<H := by
    apply div_pos (by positivity)
    nlinarith only [bp,show 0≤(b-8)^3 by positivity,show 0≤(b-8)^2 by positivity]
  have gge (d : ℕ) : 1≤G d := le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/b^d)
  have gpo (d : ℕ) : 0<G d := zero_lt_one.trans_le (gge d)
  have all (d : ℕ) (hd : d∈E) : 3≤d := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hd
    have od := odd.of_dvd_nat (Nat.dvd_of_mem_divisors mem)
    obtain ⟨t,e⟩ := od
    omega
  have above : (∏d∈E,G d)≤H := product_tail B b8 E all
  have lower : H⁻¹≤(∏d∈E,G d)⁻¹ := (inv_le_inv₀ hpos (Finset.prod_pos (fun d _ => gpo d))).mpr above
  have squeeze (d : ℕ) : (G d)⁻¹ ≤ (G d)^(μ (s/d)) ∧ (G d)^(μ (s/d))≤G d := by
    have gg := gge d
    have below : (G d)⁻¹ ≤ 1 := (inv_le_one₀ (gpo d)).mpr gg
    by_cases nz : μ (s/d)=0
    · rw [nz,zpow_zero]; exact ⟨below,gg⟩
    rcases (moebius_ne_zero_iff_eq_or.mp nz) with e|e
    · rw [e,zpow_one]; exact ⟨below.trans gg,le_rfl⟩
    · rw [e,zpow_neg_one]; exact ⟨le_rfl,below.trans gg⟩
  let V := ∏d∈E,(G d)^(μ (s/d))
  have bounds : H⁻¹≤V ∧ V≤H := by
    constructor
    · apply lower.trans
      rw [←Finset.prod_inv_distrib]
      exact Finset.prod_le_prod (fun d _ => (inv_pos.mpr (gpo d)).le) (fun d _ => (squeeze d).1)
    · exact (Finset.prod_le_prod (fun d _ => (zpow_pos (gpo d) _).le) (fun d _ => (squeeze d).2)).trans above
  have expression : (X:ℚ)/(M:ℚ)=(1+1/b)^(μ s)*V := by
    have t := normalized_cyclotomic b8 odd
    rw [←Finset.mul_prod_erase s.divisors _ (Nat.one_mem_divisors.mpr odd.pos.ne')] at t
    change (X:ℚ)/b^s.totient = (1+1/b^1)^(μ (s/1))*V at t
    simpa only [M,Nat.cast_pow,pow_one,Nat.div_one] using t
  have bn := tail_numerics bp
  have invH : H⁻¹=(b^3-2)/(b^3+1) := inv_div _ _
  have pos1 : 0 < 1+1/b := by positivity
  have lo := mul_le_mul_of_nonneg_left bounds.1 (zpow_pos pos1 (μ s)).le
  have hi := mul_le_mul_of_nonneg_left bounds.2 (zpow_pos pos1 (μ s)).le
  rw [←expression,invH] at lo
  rw [←expression] at hi
  have mpos : (0:ℚ)<M := by dsimp [M]; positivity
  have z := moebius_ne_zero_iff_eq_or.mp (moebius_ne_zero_iff_squarefree.mpr sq)
  rcases z with z|z
  · rw [z,zpow_one,show 1+1/b=(b+1)/b by field_simp] at lo hi
    have l := (lt_div_iff₀ mpos).mp (bn.2.2.1.trans_le lo)
    have num : ((b+1)/b)*((b^3+1)/(b^3-2)) < 100391/100000 := by dsimp [b]; rw [fix]; norm_num
    have h := (div_lt_iff₀ mpos).mp (hi.trans_lt num)
    exact Or.inl ⟨by exact_mod_cast (show (M:ℚ)<X by linarith),by exact_mod_cast (show (100000:ℚ)*X<100391*M by linarith)⟩
  · rw [z,zpow_neg_one,show (1+1/b)⁻¹=b/(b+1) by field_simp] at lo hi
    have l := (lt_div_iff₀ mpos).mp (bn.1.trans_le lo)
    have h := (div_lt_iff₀ mpos).mp (hi.trans_lt bn.2.1)
    field_simp at l h
    have nl : b*M<b*X+M := by linarith
    have nh : 4*b*X+3*M<4*b*M := by linarith
    dsimp only [b] at nl nh
    exact Or.inr ⟨by exact_mod_cast nl,by exact_mod_cast nh⟩

theorem pure_contradiction {X k m u : ℕ} {S : Finset ℕ} (next_comp : ¬(k+1).Prime) (k3 : 3≤k)
    (ranges : (2^m<X ∧ 4*X<5*2^m) ∨
      (2^k*2^m<2^k*X+2^m ∧ 4*2^k*X+3*2^m<4*2^k*2^m))
    (pr : ∀q∈S,q.Prime ∧ 3<q)
    (bal : X*(∏q∈S,(q+1))=2^u*(∏q∈S,q)) : False := by
  let B:=2^k
  let M:=2^m
  change (M<X ∧ 4*X<5*M) ∨ (B*M<B*X+M ∧ 4*B*X+3*M<4*B*M) at ranges
  have b8 : 8≤B := Nat.pow_le_pow_right (by decide : 0<2) k3
  have mp : 0<M := Nat.two_pow_pos m
  have den := Finset.prod_pos (s:=S) (f:=fun q : ℕ => q) (fun q h => (pr q h).1.pos)
  have more : (∏ q ∈ S,q) ≤ ∏ q ∈ S,(q+1) := Finset.prod_le_prod' (fun q _ => Nat.le_succ q)
  have leu := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left X more).trans bal.le) den
  have constraint (h : X<2^u) :
      ∃ j : ℕ, j.Prime ∧ 2^u≤(2^u-X)*2^j ∧ (2^u-X)*2^j≤3*2^u ∧ 5*2^u≤8*X := by
    obtain ⟨j,pj,oj,_,lo,hi⟩ := zero_terminal pr h bal
    have j3 : 3≤j := by have two := pj.two_le; obtain ⟨i,ei⟩ := oj; omega
    have pow : 8≤2^j := Nat.pow_le_pow_right (by decide : 0<2) j3
    have mul := Nat.mul_le_mul_left (2^u-X) pow
    exact ⟨j,pj,lo,hi,by omega⟩
  rcases ranges with ⟨l,h⟩|⟨l,h⟩
  · have mu : m<u := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (l.trans_le leu)
    have big := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤u by omega)
    rw [pow_succ] at big
    change M*2≤2^u at big
    obtain ⟨_,_,_,_,viol⟩ := constraint (by omega)
    omega
  · have xm : X<M := by
      by_contra! rev
      have v := Nat.mul_le_mul_left (4*B) rev
      omega
    let D:=M-X
    have de : D+X=M := Nat.sub_add_cancel xm.le
    have v1 : B*D<M := by nlinarith only [l,congrArg (fun z : ℕ => B*z) de]
    have v2 : 3*M<4*B*D := by nlinarith only [h,congrArg (fun z : ℕ => 4*B*z) de]
    have small := Nat.mul_le_mul_right D b8
    have mu : m≤u := by
      by_contra! rev
      have big := Nat.pow_le_pow_right (by decide : 0<2) (show u+1 ≤ m by omega)
      rw [pow_succ] at big
      change 2^u*2≤M at big
      nlinarith only [small,v1,de,leu,big]
    have mm : M≤2^u := Nat.pow_le_pow_right (by decide : 0<2) mu
    obtain ⟨j,oj,lo,hi,gain⟩ := constraint (xm.trans_le mm)
    have um : u=m := by
      by_contra! ne
      have big := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤u by omega)
      rw [pow_succ] at big
      change M*2≤2^u at big
      omega
    subst u
    change M≤D*2^j at lo
    change D*2^j≤3*M at hi
    have kj : k<j := by
      by_contra! rev
      have x := Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by decide : 0<2) rev)
      change D*2^j≤D*B at x
      nlinarith only [v1,x,lo]
    have ju : k+2≤j := by by_contra! bad; exact next_comp ((show j=k+1 by omega) ▸ oj)
    have upper := Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by decide : 0<2) ju)
    rw [pow_add] at upper
    change D*(B*4)≤D*2^j at upper
    nlinarith only [upper,hi,v2]

theorem block_product (B : ℕ) {m : ℕ} (om : Odd m) :
    (∏d∈m.divisors,((cyclotomic d ℤ).eval (-(B:ℤ))).natAbs)=B^m+1 := by
  have E := congrArg (Polynomial.eval (-(B:ℤ))) (prod_cyclotomic_eq_X_pow_sub_one om.pos ℤ)
  simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one,om.neg_pow] at E
  have abs := congrArg Int.natAbs E
  change Int.natAbsHom (∏i∈m.divisors,(cyclotomic i ℤ).eval (-(B:ℤ))) = _ at abs
  rw [map_prod] at abs
  change (∏i∈m.divisors,((cyclotomic i ℤ).eval (-(B:ℤ))).natAbs)=_ at abs
  rw [abs,show -(B:ℤ)^m-1 = -((B:ℤ)^m+1) by ring,Int.natAbs_neg]
  exact_mod_cast Int.natAbs_natCast (B^m+1)


end SquareIndexRange
#print axioms SquareIndexRange.squarefree_range
#print axioms SquareIndexRange.pure_contradiction
#print axioms SquareIndexRange.block_product

namespace SquareIndex
open FixedThreeForest Finset Polynomial FiniteEight

def marks : Finset ℕ := {5,7,11,17,23,31,47,53,71,107,127,191,383,431,647,863,971,1151}
def tail : ℚ := (8192/8190)*(32768/32767)
def step : ℚ := 2592/2590

private theorem gap {c : ℕ} (lo : 0<c) (hi : c≤52) :
    256*3^c≤255*2^(Nat.log2 (3^c)+1) ∧
    100391*tail*step^c*(2:ℚ)^(Nat.log2 (3^c))<100000*3^c := by
  have cert : ∀ (i : Fin 53), 0 < i.val → 256*3^i.val≤255*2^(Nat.log2 (3^i.val)+1) ∧
      100391*tail*step^i.val*(2:ℚ)^(Nat.log2 (3^i.val))<100000*3^i.val := by decide +kernel
  exact cert ⟨c,by omega⟩ lo

noncomputable def block (d : ℕ) := ((cyclotomic d ℤ).eval (-256)).natAbs

private theorem range {d : ℕ} (od : Odd d) (sq : Squarefree d) :
    let M := 2^(8*d.totient)
    (M<block d ∧ 100000*block d<100391*M) ∨
    (256*M<256*block d+M ∧ 1024*block d+3*M<1024*M) := by
  have r:=SquareIndexRange.squarefree_range (by decide : 8≤256) rfl od sq
  norm_num [block,pow_mul] at r ⊢
  exact r

private theorem closed {W} (h : Rules W) {x : ℕ} (xp : 0<x)
    (simple : ∀p,p.Prime → 5≤p → W p x≤1) :
    ∃P:Finset ℕ, (∀p∈P,p.Prime ∧ 5≤p ∧ 1≤W p x) ∧
      x*(∏p∈P,(p+1))=(2^(W 2 x)*3^(W 3 x))*(∏p∈P,p) := by
  obtain ⟨L,pr,cnt,bal⟩:=occurrence_list h x xp
  have nd : L.Nodup := List.nodup_iff_count_le_one.mpr (fun p=>by
    by_cases hp : p∈L
    · obtain ⟨pp,lb⟩:=pr p hp
      rw [cnt p pp lb]; exact simple p pp lb
    · simp [List.count_eq_zero_of_not_mem hp])
  refine ⟨L.toFinset,?_,?_⟩
  · intro p hp
    have mem:=List.mem_toFinset.mp hp
    obtain ⟨pp,lb⟩:=pr p mem
    exact ⟨pp,lb,(cnt p pp lb) ▸ List.count_pos_iff.mpr mem⟩
  · rw [List.prod_toFinset _ nd,List.prod_toFinset _ nd]
    simpa using bal

theorem local_price {W} (h : Rules W) {d : ℕ} (od : Odd d) (sq : Squarefree d)
    (simple : ∀p,p.Prime → 5≤p → W p (block d)≤1) :
    53≤W 3 (block d)+52*(∑p∈marks,W p (block d)) := by
  let G:=block d
  let k:=8*d.totient
  let M:=2^k
  have rng:=range od sq
  change (M<G ∧ 100000*G<100391*M) ∨ (256*M<256*G+M ∧ 1024*G+3*M<1024*M) at rng
  have mp : 0<M := Nat.two_pow_pos k
  have near : 255*M<256*G ∧ 100000*G<100391*M := by rcases rng with h|h <;> omega
  have gp : 0<G := by omega
  obtain ⟨P,pr,bal⟩:=closed h gp simple
  have zero : 0<W 3 G := by
    by_contra! no
    have neg:=SquareIndexRange.pure_contradiction (k:=8) (m:=k) (X:=G) (u:=W 2 G) (S:=P)
      (by decide) (by decide) (by
        change (M<G ∧ 4*G<5*M) ∨ (256*M<256*G+M ∧ 1024*G+3*M<1024*M)
        rcases rng with v|v
        · left; omega
        · exact Or.inr v)
      (fun p hp=>⟨(pr p hp).1,by have :=(pr p hp).2.1; omega⟩)
    exact neg (by simpa [show W 3 G=0 by omega] using bal)
  by_cases hit : ∃p∈P,p∈marks
  · obtain ⟨p,hp,inside⟩:=hit
    have sum:=single_le_sum (f:=fun p=>W p G) (fun _ _=>Nat.zero_le _) inside
    have mark:=(pr p hp).2.2
    change 53≤W 3 G+52*(∑p∈marks,W p G)
    omega
  have far (q : ℕ) (hq : q∈P) (smooth : ChargedSmoothTail.smoothSuccessor q) : 2591≤q := by
    by_contra! small
    have qin:=ScarceMillion.small_complete (pr q hq).1 (pr q hq).2.1 (by omega) (fun p hp=>
      smooth p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    have list : ∀q∈ScarceMillion.allSmooth,q<2591 → q∈marks := by decide +kernel
    exact hit ⟨q,hq,list q qin small⟩
  have bound : 53≤W 3 G := by
    by_contra! bad
    obtain ⟨prior,sep⟩:=gap zero (by omega)
    let t:=W 2 G
    let c:=W 3 G
    let j:=Nat.log2 (3^c)
    have mass : G≤2^t*3^c := mass_ge h gp
    have idx : k≤t+j := by
      by_contra! no
      have le:=Nat.pow_le_pow_right (by decide : 0<2) (show t+(j+1)≤k by omega)
      rw [pow_add] at le
      change 2^t*2^(j+1)≤M at le
      have a:=Nat.mul_le_mul_left (2^t) prior
      change 2^t*(256*3^c)≤2^t*(255*2^(j+1)) at a
      nlinarith only [a,Nat.mul_le_mul_left 255 le,Nat.mul_le_mul_left 256 mass,near.1]
    have ub:=ChargedSmoothTail.cutoff gp (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) bal (by decide : 128≤2591) far
    have up := (div_le_iff₀ (by exact_mod_cast gp : (0:ℚ)<G)).mp ub
    push_cast at up
    have weight : ChargedSmoothTail.weight 2591 = step := by norm_num [ChargedSmoothTail.weight,step]
    rw [weight] at up
    change (2:ℚ)^t*3^c ≤ tail*step^c*G at up
    have pp : (0:ℚ)<tail*step^c := by unfold tail step; positivity
    have gy : (100000:ℚ)*G<100391*2^t*2^j := by
      have y:=Nat.pow_le_pow_right (by decide : 0<2) idx
      rw [pow_add] at y
      exact_mod_cast (near.2.trans_le (Nat.mul_le_mul_left 100391 y) : 100000*G<100391*(2^t*2^j)) |>.trans_eq (Nat.mul_assoc ..).symm
    have q := mul_lt_mul_of_pos_left gy pp
    have rr := mul_lt_mul_of_pos_left sep (by positivity : (0:ℚ)<2^t)
    nlinarith only [q,rr,mul_le_mul_of_nonneg_left up (by norm_num : (0:ℚ)≤100000)]
  exact bound.trans (Nat.le_add_right _ _)

end SquareIndex
#print axioms SquareIndex.local_price

namespace SquareIndex
open FixedThreeForest Finset Polynomial FiniteEight

theorem distinct_four {W} (h : Rules W) {m : ℕ} (hm : Odd m)
    (ternary : W 3 (256^m+1)+W 3 (3^764+1)≤764)
    (simple : ∀p,p.Prime → 5≤p → W p (256^m+1)+W p (3^764+1)≤1) :
    m.primeFactors.card≤4 := by
  classical
  let A:=256^m+1
  let D:=m.divisors
  let S:=D.filter Squarefree
  let V (x : ℕ):=W 3 x+52*(∑p∈marks,W p x)
  have mul (x y : ℕ) (hx:x≠0) (hy:y≠0) : V (x*y)=V x+V y := by
    simp only [V,h.mult _ _ _ hx hy,sum_add_distrib,Nat.mul_add]
    omega
  have product : (∏d∈D,block d)=A := SquareIndexRange.block_product 256 hm
  have ap : A≠0 := by dsimp only [A]; positivity
  have bp (d : ℕ) (hd : d∈D) : block d≠0 :=
    Finset.prod_ne_zero_iff.mp (product.symm ▸ ap) d hd
  have dvd (d : ℕ) (hd : d∈D) : block d∣A := product ▸ dvd_prod_of_mem _ hd
  have add (T : Finset ℕ) (sub : T⊆D) : V (∏d∈T,block d)=∑d∈T,V (block d) := by
    induction T using Finset.induction_on with
    | empty => have v:=mul 1 1 (by decide) (by decide); simp at v ⊢; omega
    | insert d T off ih =>
      have inc := fun q (hq:q∈T)=>sub (mem_insert_of_mem hq)
      rw [prod_insert off,sum_insert off,mul _ _ (bp d (sub (mem_insert_self ..)))
        (prod_ne_zero_iff.mpr (fun q hq=>bp q (inc q hq))),ih inc]
  have priced (d : ℕ) (sd : d∈S) : 53≤V (block d) := by
    obtain ⟨hd,sq⟩:=mem_filter.mp sd
    exact local_price h (hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd)) sq (fun p pr lb=>
      (weight_mono h p ap (dvd d hd)).trans ((Nat.le_add_right _ _).trans (simple p pr lb)))
  have sum:=sum_le_sum priced
  rw [sum_const,smul_eq_mul] at sum
  have le:=sum_le_sum_of_subset (f:=fun d=>V (block d)) (show S⊆D from filter_subset ..)
  have total:=add D (fun _ i=>i)
  rw [product] at total
  have pay : S.card*53≤V A := sum.trans (le.trans_eq total.symm)
  have threeSeven:=FiniteEight.seed_marks h (e:=764) (by decide)
  have no7 : W 7 A=0 := by have :=simple 7 (by decide) (by decide); dsimp [A]; omega
  have primes : ∀p∈marks,p.Prime ∧ 5≤p := by decide +kernel
  have s:=sum_le_sum (s:=marks.erase 7) (f:=fun p=>W p A) (g:=fun _=>1) (fun p hp=>
    (Nat.le_add_right _ _).trans (simple p (primes p (mem_of_mem_erase hp)).1 (primes p (mem_of_mem_erase hp)).2))
  have card : (marks.erase 7).card=17 := by decide
  rw [sum_const,smul_eq_mul,mul_one,card] at s
  have cap : (∑p∈marks,W p A)≤17 := by
    rw [←add_sum_erase _ (fun p=>W p A) (by decide : 7∈marks),no7,zero_add]; exact s
  have distinct : S.card=2^m.primeFactors.card := by
    have v:=congrArg Multiset.card (Nat.divisors_filter_squarefree hm.pos.ne')
    simpa only [Multiset.card_map,Finset.card_val,Finset.card_powerset,Nat.factors_eq,
      List.toFinset_coe,Nat.toFinset_factors] using v
  have upper : S.card≤31 := by
    change S.card*53≤W 3 A+52*(∑p∈marks,W p A) at pay
    change W 3 A+W 3 (3^764+1)≤764 at ternary
    omega
  by_contra! many
  have exp:=Nat.pow_le_pow_right (by decide : 0<2) (show 5 ≤ m.primeFactors.card by omega)
  omega

theorem actual_distinct_four {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only3 : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (hm : Odd m)
    (ha : padicValNat 2 n=8*m) (he : n.factorization 3=764) : m.primeFactors.card≤4 := by
  obtain ⟨W,h,th,simple⟩:=unitary_model hn only3 hm ha (by rw [he])
  rw [he] at th simple
  exact distinct_four h hm th simple
end SquareIndex
#print axioms SquareIndex.actual_distinct_four

namespace SquareIndex
open FixedThreeForest FiniteEight Finset

theorem small_support_size {m N : ℕ} (off : ¬3∣m) (card : m.primeFactors.card≤4)
    (cap : (∑p∈m.primeFactors,stages p (m.factorization p))≤N) :
    2*m.primeFactorsList.length + (∑p∈m.primeFactors,if p%3=1 then m.factorization p else 0) ≤ 3*N+4 := by
  let K:=m.primeFactors
  let v:=m.factorization
  have point (p : ℕ) (ip : p∈K) : 2*v p+(if p%3=1 then v p else 0)≤3*stages p (v p)+1 := by
    have o : ¬3∣p := fun hp=>off (hp.trans (Nat.dvd_of_mem_primeFactors ip))
    have z:=count_le (e:=v p) o
    rw [lower_count] at z
    split_ifs at * <;> omega
  have sum:=sum_le_sum point
  simp only [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul,mul_one] at sum
  have len : m.primeFactorsList.length=∑p∈K,v p := by
    rw [←ArithmeticFunction.cardFactors_apply,ArithmeticFunction.cardFactors_eq_sum_factorization]
    rfl
  change K.card≤4 at card
  change (∑p∈K,stages p (v p))≤N at cap
  change 2*m.primeFactorsList.length+(∑p∈K,if p%3=1 then v p else 0)≤3*N+4
  omega

theorem all_limits {W} (h : Rules W) {m : ℕ} (hm : Odd m)
    (th : W 3 (256^m+1)+W 3 (3^764+1)≤764)
    (simple : ∀p,p.Prime → 5≤p → W p (256^m+1)+W p (3^764+1)≤1) :
    m.primeFactorsList.length≤29 ∧ m.primeFactors.card≤4 ∧
      ∀p∈m.primeFactors,m.factorization p≤27 ∧ (p%3=1 → m.factorization p≤18) := by
  obtain ⟨off,st⟩:=DistinctStageInventory.stages18 hm h th simple
  have four:=distinct_four h hm th simple
  have sz := small_support_size off four st
  exact ⟨by omega,four,(DistinctStageInventory.size off st).2.2⟩

theorem unitary_limits {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only3 : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (hm : Odd m)
    (ha : padicValNat 2 n=8*m) (he : n.factorization 3=764) :
    m.primeFactorsList.length≤29 ∧ m.primeFactors.card≤4 ∧
      ∀p∈m.primeFactors,m.factorization p≤27 ∧ (p%3=1 → m.factorization p≤18) := by
  obtain ⟨W,h,th,simple⟩:=unitary_model hn only3 hm ha (by rw [he])
  rw [he] at th simple
  exact all_limits h hm th simple

theorem marking_limits {T : (ℕ→ℕ)→ℕ→ℕ→ℕ→ℕ}
    (rules : ∀g b c, T g b c 2=b ∧ T g b c 3=c ∧
      (∀x y:ℕ,x≠0 → y≠0 → T g b c (x*y)=T g b c x+T g b c y) ∧
      (∀p:ℕ,p.Prime → 3<p → T g b c p=g p+T g b c (p+1)))
    {m : ℕ} (hm : Odd m)
    (fits : ∀(g:ℕ→ℕ) (B c:ℕ),(∀p,B<p → g p=0) →
      T g 0 c ((256^m+1)*(1+3^764))≤764*c+∑p∈Finset.range (B+1),g p) :
    m.primeFactorsList.length≤29 ∧ m.primeFactors.card≤4 ∧
      ∀p∈m.primeFactors,m.factorization p≤27 ∧ (p%3=1 → m.factorization p≤18) := by
  obtain ⟨W,h,th,simple⟩:=marking_model rules hm (by decide : 764%8=4) fits
  exact all_limits h hm th simple

end SquareIndex
#print axioms SquareIndex.unitary_limits
#print axioms SquareIndex.marking_limits


/- The normalized squarefree cyclotomic estimates, Mersenne endpoint and
pure-component contradiction are adapted from @sobrien032 (0ecd33a93f).
The fixed base 256 needs a tighter upper ratio on the positive side.
Its consecutive Mersenne exponent 9 is composite, so absence of a flat
squarefree block follows without the odd-exponent assumption in that source. -/
namespace VariableWindow
open Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen one_add_le_B two_pow_of_no_odd_prime)
private theorem quadruple_tail (L : Finset ℕ) (a : ℕ) (ha : 4 ≤ a)
    (minimum : ∀ q ∈ L, a ≤ q) (gap : ∀ q ∈ L, ∀ s ∈ L, q < s → 4*q+3 ≤ s) :
    (∏ q ∈ L, ((q:ℚ)+1)/((q:ℚ)-1)) ≤ ((a:ℚ)+1)/((a:ℚ)-2) := by
  induction L using Finset.strongInductionOn generalizing a with
  | _ L ih =>
    have ha' : (4:ℚ) ≤ a := by exact_mod_cast ha
    rcases L.eq_empty_or_nonempty with rfl | hn
    · simp only [prod_empty,le_div_iff₀ (by linarith : (0:ℚ) < a-2)]
      linarith
    let m := L.min' hn
    have hm := L.min'_mem hn
    have ham := minimum m hm
    have hm' : (a:ℚ) ≤ m := by exact_mod_cast ham
    have big : 4 ≤ 4*m+3 := by omega
    have tail := ih (L.erase m) (Finset.erase_ssubset hm) (4*m+3) big
      (fun q h => gap m hm q (mem_of_mem_erase h)
        (lt_of_le_of_ne (L.min'_le _ (mem_of_mem_erase h)) (ne_of_mem_erase h).symm))
      (fun q hq s hs => gap q (mem_of_mem_erase hq) s (mem_of_mem_erase hs))
    rw [←Finset.mul_prod_erase L _ hm]
    have positive : (0:ℚ) ≤ ((m:ℚ)+1)/(m-1) := div_nonneg (by linarith) (by linarith)
    calc
      _ ≤ ((m:ℚ)+1)/(m-1) * ((((4*m+3:ℕ):ℚ)+1)/(((4*m+3:ℕ):ℚ)-2)) :=
        mul_le_mul_of_nonneg_left tail positive
      _ ≤ ((m:ℚ)+1)/(m-2) := by
        push_cast
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith [sq_nonneg (m:ℚ)]
      _ ≤ ((a:ℚ)+1)/(a-2) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

private theorem component_one_factor {r u : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S,p.Prime) (bal : r*(∏ p ∈ S,(p+1))=2^u*(∏ p ∈ S,p)) {m : ℕ} (hm : m ∈ S) :
    r*(m+1) ≤ 2^u*m := by
  have comp : (∏ p ∈ S.erase m,p) ≤ ∏ p ∈ S.erase m,(p+1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have pos : 0 < ∏ p ∈ S.erase m,p := Finset.prod_pos fun p h => (pr p (mem_of_mem_erase h)).pos
  rw [←Finset.mul_prod_erase S (fun p : ℕ => p+1) hm,←Finset.mul_prod_erase S (fun p : ℕ => p) hm] at bal
  apply Nat.le_of_mul_le_mul_right _ pos
  calc _ ≤ (r*(m+1))*(∏ p ∈ S.erase m,(p+1)) := Nat.mul_le_mul_left _ comp
       _ = _ := by simpa only [mul_assoc] using bal

/-- A charge-free isolated component forces a specific odd Mersenne index. -/
theorem zero_terminal {r u : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ 3 < p) (strict : r < 2^u)
    (bal : r*(∏ p ∈ S,(p+1))=2^u*(∏ p ∈ S,p)) :
    ∃ k : ℕ, k.Prime ∧ Odd k ∧ 2^k-1 ∈ S ∧
      2^u ≤ (2^u-r)*2^k ∧ (2^u-r)*2^k ≤ 3*2^u := by
  classical
  have p2 (p) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 := ⟨(pr p hp).1,by have := (pr p hp).2; omega⟩
  have clean : ∀ p : ℕ, p.Prime → p ∣ 2^u → p ∈ ({2} : Finset ℕ) := by
    intro p pp dv
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow dv))
  have identity : (2^0+1)*r*(∏ p ∈ S,(p+1))=2^(0+1)*(2^u)*(∏ p ∈ S,p) := by
    calc _ = 2*(r*(∏ p ∈ S,(p+1))) := by ring
         _ = _ := by rw [bal]; ring
  obtain ⟨L,sub,leaves,bound⟩ := master_gen p2 clean (by positivity) identity
    (fun q => ((q:ℚ)+1)/(q-1:ℚ)) (fun p hp => ⟨one_add_le_B (pr p hp).1.two_le,le_rfl⟩)
    (fun _ _ _ _ _ _ h => (h rfl).elim)
  have sq : (r:ℚ) < (2:ℚ)^u := by exact_mod_cast strict
  have scaled : (2:ℚ)^u ≤ r*(∏ q ∈ L,((q:ℚ)+1)/(q-1:ℚ)) := by
    norm_num only [pow_zero,div_one,one_add_one_eq_two,Nat.cast_pow,Nat.cast_ofNat] at bound
    field_simp at bound
    linarith
  have hn : L.Nonempty := by
    by_contra empty
    have eq := Finset.not_nonempty_iff_eq_empty.mp empty
    simp [eq] at scaled
    linarith
  have shape (q) (hq : q ∈ L) : ∃ k : ℕ, k.Prime ∧ Odd k ∧ q+1=2^k := by
    obtain ⟨k,hk⟩ := two_pow_of_no_odd_prime (M:=q+1) (by
      intro c pc c2 dv
      exact c2 (mem_singleton.mp (leaves q hq c pc c2 dv)))
    have eq : 2^k-1=q := by omega
    have kp : k.Prime := Nat.Prime.of_mersenne (by simpa only [mersenne,eq] using (pr q (sub hq)).1)
    refine ⟨k,kp,kp.odd_of_ne_two ?_,hk⟩
    rintro rfl
    have := (pr q (sub hq)).2
    norm_num at hk
    omega
  let m := L.min' hn
  have hm : m ∈ L := L.min'_mem hn
  have m4 : 4 ≤ m := (pr _ (sub hm)).2
  obtain ⟨k,kp,ko,mk⟩ := shape m hm
  have spread (q) (hq : q ∈ L) (s) (hs : s ∈ L) (lt : q < s) : 4*q+3 ≤ s := by
    obtain ⟨j,_,oj,ej⟩ := shape q hq
    obtain ⟨k,_,ok,ek⟩ := shape s hs
    have jk : j < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have skip : j+2 ≤ k := by obtain ⟨b,hb⟩ := oj; obtain ⟨c,hc⟩ := ok; omega
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) skip
    rw [pow_add] at power
    norm_num at power
    omega
  have tail := quadruple_tail L m m4 (fun q hq => L.min'_le _ hq) spread
  have one := component_one_factor (fun p h => (pr p h).1) bal (sub hm)
  have total := scaled.trans (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg r))
  have m4q : 4 ≤ (m:ℚ) := by exact_mod_cast m4
  rw [←mul_div_assoc,le_div_iff₀ (by linarith)] at total
  have weak : 2^u*(m-2) ≤ r*(m+1) := by
    exact_mod_cast (by simpa only [Nat.cast_sub (by omega : 2 ≤ m),Nat.cast_ofNat] using total :
      (2:ℚ)^u*((m-2:ℕ):ℚ) ≤ r*(m+1))
  have rep := Nat.sub_add_cancel strict.le
  have cutoff := Nat.sub_add_cancel (show 2 ≤ m by omega)
  have placed : 2^k-1 = m := by omega
  refine ⟨k,kp,ko,(by rw [placed]; exact sub hm),?_,?_⟩
  · rw [←mk]
    nlinarith only [one,rep,congrArg (fun z : ℕ => z*(m+1)) rep]
  · rw [←mk]
    nlinarith only [weak,rep,congrArg (fun z : ℕ => z*(m+1)) rep,congrArg (fun z : ℕ => 2^u*z) cutoff]

private theorem nat_abs_prod (S : Finset ℕ) (f : ℕ → ℤ) :
    (∏d∈S,f d).natAbs=∏d∈S,(f d).natAbs := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S old ih => rw [Finset.prod_insert old,Finset.prod_insert old,Int.natAbs_mul,ih]

/-- Möbius inversion after division by the leading monomial. -/
theorem normalized_cyclotomic {B s : ℕ} (b8 : 8≤B) (os : Odd s) :
    (((cyclotomic s ℤ).eval (-(B:ℤ))).natAbs : ℚ)/(B:ℚ)^s.totient =
      ∏ i ∈ s.divisors,(1+1/(B:ℚ)^i)^(μ (s/i)) := by
  let f := fun d : ℕ => (((cyclotomic d ℤ).eval (-(B:ℤ))).natAbs : ℚ)/(B:ℚ)^d.totient
  let g := fun d : ℕ => 1+1/(B:ℚ)^d
  have bp : 0<(B:ℚ) := by exact_mod_cast (by omega : 0<B)
  have pos {d : ℕ} (hd : 0<d) : (cyclotomic d ℤ).eval (-(B:ℤ))≠0 := by
    by_cases big : 2<d
    · exact (cyclotomic_pos big (-(B:ℤ))).ne'
    interval_cases d <;> norm_num [cyclotomic_one,cyclotomic_two] <;> omega
  have nf (d : ℕ) (hd : 0<d) : f d ≠ 0 := by
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (pos hd))) (pow_ne_zero _ bp.ne')
  have ng (d : ℕ) (_ : 0<d) : g d≠0 := by dsimp [g]; positivity
  have fac (d : ℕ) (hd : 0<d) (od : Odd d) : (∏i∈d.divisors,f i)=g d := by
    have val := congrArg (Polynomial.eval (-(B:ℤ))) (prod_cyclotomic_eq_X_pow_sub_one hd ℤ)
    simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one,od.neg_pow] at val
    have abs : (∏i∈d.divisors,((cyclotomic i ℤ).eval (-(B:ℤ))).natAbs)=B^d+1 := by
      rw [←nat_abs_prod,val,show -(B:ℤ)^d-1 = -((B:ℤ)^d+1) by ring,Int.natAbs_neg]
      exact_mod_cast (Int.natAbs_natCast (B^d+1))
    dsimp only [f,g]
    rw [Finset.prod_div_distrib,←Nat.cast_prod,abs,Finset.prod_pow_eq_pow_sum,Nat.sum_totient]
    push_cast
    field_simp
  have inv := (prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero (R:=ℚ) (s:={d : ℕ | Odd d})
    (fun _ _ hd ho => ho.of_dvd_nat hd) nf ng).mp fac s os.pos os
  rw [Nat.prod_divisorsAntidiagonal' (fun a b => g b^(μ a))] at inv
  exact inv.symm

/-- The aggregate omitted factors are controlled by the first remaining power B³. -/
private theorem product_tail (B : ℕ) (b8 : 8≤B) (E : Finset ℕ) (large : ∀ d∈E,3≤d) :
    (∏d∈E,(1+1/(B:ℚ)^d)) ≤ (((B:ℚ)^3+1)/((B:ℚ)^3-2)) := by
  classical
  let V := E.image (fun d => B^d)
  have inj := Nat.pow_right_injective (by omega : 2≤B)
  have low {d : ℕ} (dh : d∈E) := Nat.pow_le_pow_right (by omega : 0<B) (large d dh)
  have min (q : ℕ) (h : q∈V) : B^3≤q := by
    obtain ⟨d,dh,rfl⟩ := Finset.mem_image.mp h
    exact low dh
  have bp3 : 4≤B^3 := by nlinarith only [b8,Nat.mul_le_mul b8 b8,Nat.mul_le_mul (Nat.mul_le_mul b8 b8) b8]
  have gap (q : ℕ) (hq : q∈V) (r : ℕ) (hr : r∈V) (qr : q<r) : 4*q+3≤r := by
    obtain ⟨d,dh,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨e,eh,rfl⟩ := Finset.mem_image.mp hr
    have de : d<e := (Nat.pow_lt_pow_iff_right (by omega : 1<B)).mp qr
    have h := Nat.pow_le_pow_right (by omega : 0<B) (show d+1≤e by omega)
    rw [pow_succ] at h
    have hq : 4≤B^d := bp3.trans (low dh)
    nlinarith only [Nat.mul_le_mul_right (B^d) b8,h,hq]
  have cut := quadruple_tail V (B^3) bp3 min gap
  rw [Finset.prod_image (fun _ _ _ _ eq => inj eq)] at cut
  push_cast at cut
  apply le_trans _ cut
  apply Finset.prod_le_prod (fun d _ => by positivity)
  intro d dh
  have en : 4≤(B:ℚ)^d := by exact_mod_cast bp3.trans (low dh)
  rw [le_div_iff₀ (by linarith)]
  field_simp
  nlinarith

private theorem tail_numerics {b : ℚ} (hb : 8≤b) :
    1-1/b < (b/(b+1))*((b^3-2)/(b^3+1)) ∧
    (b/(b+1))*((b^3+1)/(b^3-2)) < 1-3/(4*b) ∧
    1 < ((b+1)/b)*((b^3-2)/(b^3+1)) ∧
    ((b+1)/b)*((b^3+1)/(b^3-2)) < 5/4 := by
  obtain ⟨v,hv,rfl⟩ : ∃ v : ℚ, 0≤v ∧ b=v+8 := ⟨b-8,by linarith,by ring⟩
  have bp : 0<v+8 := by positivity
  have hi : 0<(v+8)^3-2 := by
    ring_nf
    positivity
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> rw [←sub_pos] <;> ring_nf <;> positivity

/-- Every squarefree odd cyclotomic block at B≥8 lies just to one side of
its leading monomial, in two disjoint explicit intervals. -/
theorem squarefree_range {B s : ℕ} (b8 : 8≤B) (large : 256≤B) (odd : Odd s) (sq : Squarefree s) :
    let X:=((cyclotomic s ℤ).eval (-(B:ℤ))).natAbs
    let M:=B^s.totient
    (μ s=1 ∧ M<X ∧ 100000*X<100391*M) ∨ (μ s= -1 ∧ B*M<B*X+M ∧ 4*B*X+3*M<4*B*M) := by
  classical
  intro X M
  let b := (B:ℚ)
  let G := fun d : ℕ => 1+1/b^d
  let E := s.divisors.erase 1
  let H := (b^3+1)/(b^3-2)
  have bp : (8:ℚ)≤b := by dsimp [b]; exact_mod_cast b8
  have pos : 0<b := by linarith
  have hpos : 0<H := by
    apply div_pos (by positivity)
    nlinarith only [bp,show 0≤(b-8)^3 by positivity,show 0≤(b-8)^2 by positivity]
  have gge (d : ℕ) : 1≤G d := le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/b^d)
  have gpo (d : ℕ) : 0<G d := zero_lt_one.trans_le (gge d)
  have all (d : ℕ) (hd : d∈E) : 3≤d := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hd
    have od := odd.of_dvd_nat (Nat.dvd_of_mem_divisors mem)
    obtain ⟨t,e⟩ := od
    omega
  have above : (∏d∈E,G d)≤H := product_tail B b8 E all
  have lower : H⁻¹≤(∏d∈E,G d)⁻¹ := (inv_le_inv₀ hpos (Finset.prod_pos (fun d _ => gpo d))).mpr above
  have squeeze (d : ℕ) : (G d)⁻¹ ≤ (G d)^(μ (s/d)) ∧ (G d)^(μ (s/d))≤G d := by
    have gg := gge d
    have below : (G d)⁻¹ ≤ 1 := (inv_le_one₀ (gpo d)).mpr gg
    by_cases nz : μ (s/d)=0
    · rw [nz,zpow_zero]; exact ⟨below,gg⟩
    rcases (moebius_ne_zero_iff_eq_or.mp nz) with e|e
    · rw [e,zpow_one]; exact ⟨below.trans gg,le_rfl⟩
    · rw [e,zpow_neg_one]; exact ⟨le_rfl,below.trans gg⟩
  let V := ∏d∈E,(G d)^(μ (s/d))
  have bounds : H⁻¹≤V ∧ V≤H := by
    constructor
    · apply lower.trans
      rw [←Finset.prod_inv_distrib]
      exact Finset.prod_le_prod (fun d _ => (inv_pos.mpr (gpo d)).le) (fun d _ => (squeeze d).1)
    · exact (Finset.prod_le_prod (fun d _ => (zpow_pos (gpo d) _).le) (fun d _ => (squeeze d).2)).trans above
  have expression : (X:ℚ)/(M:ℚ)=(1+1/b)^(μ s)*V := by
    have t := normalized_cyclotomic b8 odd
    rw [←Finset.mul_prod_erase s.divisors _ (Nat.one_mem_divisors.mpr odd.pos.ne')] at t
    change (X:ℚ)/b^s.totient = (1+1/b^1)^(μ (s/1))*V at t
    simpa only [M,Nat.cast_pow,pow_one,Nat.div_one] using t
  have bn := tail_numerics bp
  have invH : H⁻¹=(b^3-2)/(b^3+1) := inv_div _ _
  have pos1 : 0 < 1+1/b := by positivity
  have lo := mul_le_mul_of_nonneg_left bounds.1 (zpow_pos pos1 (μ s)).le
  have hi := mul_le_mul_of_nonneg_left bounds.2 (zpow_pos pos1 (μ s)).le
  rw [←expression,invH] at lo
  rw [←expression] at hi
  have mpos : (0:ℚ)<M := by dsimp [M]; positivity
  have z := moebius_ne_zero_iff_eq_or.mp (moebius_ne_zero_iff_squarefree.mpr sq)
  rcases z with z|z
  · rw [z,zpow_one,show 1+1/b=(b+1)/b by field_simp] at lo hi
    have l := (lt_div_iff₀ mpos).mp (bn.2.2.1.trans_le lo)
    have num : ((b+1)/b)*((b^3+1)/(b^3-2)) < 100391/100000 := by
      have hb : (256:ℚ)≤b := by dsimp [b]; exact_mod_cast large
      obtain ⟨v,hv,hb'⟩ : ∃v:ℚ,0≤v ∧ b=v+256 := ⟨b-256,by linarith,by ring⟩
      rw [hb']
      have h₀ : 0<v+256 := by positivity
      have h₁ : 0<(v+256)^3-2 := by ring_nf; positivity
      field_simp
      rw [←sub_pos]
      ring_nf
      positivity
    have h := (div_lt_iff₀ mpos).mp (hi.trans_lt num)
    exact Or.inl ⟨z,by exact_mod_cast (show (M:ℚ)<X by linarith),by exact_mod_cast (show (100000:ℚ)*X<100391*M by linarith)⟩
  · rw [z,zpow_neg_one,show (1+1/b)⁻¹=b/(b+1) by field_simp] at lo hi
    have l := (lt_div_iff₀ mpos).mp (bn.1.trans_le lo)
    have h := (div_lt_iff₀ mpos).mp (hi.trans_lt bn.2.1)
    field_simp at l h
    have nl : b*M<b*X+M := by linarith
    have nh : 4*b*X+3*M<4*b*M := by linarith
    dsimp only [b] at nl nh
    exact Or.inr ⟨z,by exact_mod_cast nl,by exact_mod_cast nh⟩


end VariableWindow
#print axioms VariableWindow.squarefree_range

/- A uniform price for selected cyclotomic divisors. -/
namespace PricedDivisors
open FixedThreeForest Finset Polynomial FiniteEight
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius
abbrev marks := SquareIndex.marks
abbrev tail := SquareIndex.tail
abbrev step := SquareIndex.step
noncomputable abbrev block := SquareIndex.block
private theorem gap {c : ℕ} (lo : 0<c) (hi : c≤52) :
    256*3^c≤255*2^(Nat.log2 (3^c)+1) ∧
    100391*tail*step^c*(2:ℚ)^(Nat.log2 (3^c))<100000*3^c := by
  have cert : ∀ (i : Fin 53), 0 < i.val → 256*3^i.val≤255*2^(Nat.log2 (3^i.val)+1) ∧
      100391*tail*step^i.val*(2:ℚ)^(Nat.log2 (3^i.val))<100000*3^i.val := by decide +kernel
  exact cert ⟨c,by omega⟩ lo

private theorem closed {W} (h : Rules W) {x : ℕ} (xp : 0<x)
    (simple : ∀p,p.Prime → 5≤p → W p x≤1) :
    ∃P:Finset ℕ, (∀p∈P,p.Prime ∧ 5≤p ∧ 1≤W p x) ∧
      x*(∏p∈P,(p+1))=(2^(W 2 x)*3^(W 3 x))*(∏p∈P,p) := by
  obtain ⟨L,pr,cnt,bal⟩:=occurrence_list h x xp
  have nd : L.Nodup := List.nodup_iff_count_le_one.mpr (fun p=>by
    by_cases hp : p∈L
    · obtain ⟨pp,lb⟩:=pr p hp
      rw [cnt p pp lb]; exact simple p pp lb
    · simp [List.count_eq_zero_of_not_mem hp])
  refine ⟨L.toFinset,?_,?_⟩
  · intro p hp
    have mem:=List.mem_toFinset.mp hp
    obtain ⟨pp,lb⟩:=pr p mem
    exact ⟨pp,lb,(cnt p pp lb) ▸ List.count_pos_iff.mpr mem⟩
  · rw [List.prod_toFinset _ nd,List.prod_toFinset _ nd]
    simpa using bal

theorem price_of_window {W} (h : Rules W) {G K u : ℕ} (u8 : 8≤u)
    (rng : (2^K<G ∧ 100000*G<100391*2^K) ∨
      (¬(u+1).Prime ∧ 2^u*2^K<2^u*G+2^K ∧ 4*2^u*G+3*2^K<4*2^u*2^K))
    (simple : ∀p,p.Prime → 5≤p → W p G≤1) :
    53≤W 3 G+52*(∑p∈marks,W p G) := by
  let M:=2^K
  let B:=2^u
  have big : 256≤B := Nat.pow_le_pow_right (by decide : 0<2) u8
  have mp : 0<M := Nat.two_pow_pos K
  change (M<G ∧ 100000*G<100391*M) ∨ (¬(u+1).Prime ∧ B*M<B*G+M ∧ 4*B*G+3*M<4*B*M) at rng
  have near : 255*M<256*G ∧ 100000*G<100391*M := by
    rcases rng with h|⟨_,l,r⟩
    · omega
    · have lt : G<M := by
        by_contra! rev
        have v:=Nat.mul_le_mul_left (4*B) rev
        omega
      have eq := Nat.sub_add_cancel lt.le
      have den : B*(M-G)<M := by nlinarith only [congrArg (fun x:ℕ=>B*x) eq,l]
      have step := Nat.mul_le_mul_right (M-G) big
      omega
  have gp : 0<G := by omega
  obtain ⟨P,pr,bal⟩:=closed h gp simple
  have zero : 0<W 3 G := by
    by_contra! no
    have pb : G*(∏p∈P,(p+1))=2^(W 2 G)*(∏p∈P,p) := by simpa [show W 3 G=0 by omega] using bal
    have props := fun p hp=>And.intro (pr p hp).1 (show 3<p by have :=(pr p hp).2.1; omega)
    rcases rng with hi|⟨nc,lo,up⟩
    · exact SquareIndexRange.pure_contradiction (k:=8) (m:=K) (by decide) (by decide)
        (Or.inl ⟨hi.1,by omega⟩) props pb
    · exact SquareIndexRange.pure_contradiction (k:=u) (m:=K) nc (by omega) (Or.inr ⟨lo,up⟩) props pb
  by_cases hit : ∃p∈P,p∈marks
  · obtain ⟨p,hp,inside⟩:=hit
    have sum:=single_le_sum (f:=fun p=>W p G) (fun _ _=>Nat.zero_le _) inside
    have mark:=(pr p hp).2.2
    change 53≤W 3 G+52*(∑p∈marks,W p G)
    omega
  have far (q : ℕ) (hq : q∈P) (smooth : ChargedSmoothTail.smoothSuccessor q) : 2591≤q := by
    by_contra! small
    have qin:=ScarceMillion.small_complete (pr q hq).1 (pr q hq).2.1 (by omega) (fun p hp=>
      smooth p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    have list : ∀q∈ScarceMillion.allSmooth,q<2591 → q∈marks := by decide +kernel
    exact hit ⟨q,hq,list q qin small⟩
  have bound : 53≤W 3 G := by
    by_contra! bad
    obtain ⟨prior,sep⟩:=gap zero (by omega)
    let t:=W 2 G
    let c:=W 3 G
    let j:=Nat.log2 (3^c)
    have mass : G≤2^t*3^c := mass_ge h gp
    have idx : K≤t+j := by
      by_contra! no
      have le:=Nat.pow_le_pow_right (by decide : 0<2) (show t+(j+1)≤K by omega)
      rw [pow_add] at le
      change 2^t*2^(j+1)≤M at le
      have a:=Nat.mul_le_mul_left (2^t) prior
      change 2^t*(256*3^c)≤2^t*(255*2^(j+1)) at a
      nlinarith only [a,Nat.mul_le_mul_left 255 le,Nat.mul_le_mul_left 256 mass,near.1]
    have ub:=ChargedSmoothTail.cutoff gp (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) bal (by decide : 128≤2591) far
    have up := (div_le_iff₀ (by exact_mod_cast gp : (0:ℚ)<G)).mp ub
    push_cast at up
    have weight : ChargedSmoothTail.weight 2591 = step := by norm_num [ChargedSmoothTail.weight,step,SquareIndex.step]
    rw [weight] at up
    change (2:ℚ)^t*3^c ≤ tail*step^c*G at up
    have pp : (0:ℚ)<tail*step^c := by norm_num [tail,step,SquareIndex.tail,SquareIndex.step]
    have gy : (100000:ℚ)*G<100391*2^t*2^j := by
      have y:=Nat.pow_le_pow_right (by decide : 0<2) idx
      rw [pow_add] at y
      exact_mod_cast (near.2.trans_le (Nat.mul_le_mul_left 100391 y) : 100000*G<100391*(2^t*2^j)) |>.trans_eq (Nat.mul_assoc ..).symm
    have q := mul_lt_mul_of_pos_left gy pp
    have rr := mul_lt_mul_of_pos_left sep (by positivity : (0:ℚ)<2^t)
    nlinarith only [q,rr,mul_le_mul_of_nonneg_left up (by norm_num : (0:ℚ)≤100000)]
  exact bound.trans (Nat.le_add_right _ _)

theorem eval_price {W} (h : Rules W) {s u : ℕ} (u8 : 8≤u) (odd : Odd s)
    (sq : Squarefree s) (ok : μ s=1 ∨ ¬(u+1).Prime)
    (simple : ∀p,p.Prime → 5≤p → W p (((cyclotomic s ℤ).eval (-((2^u:ℕ):ℤ))).natAbs)≤1) :
    let X:=((cyclotomic s ℤ).eval (-((2^u:ℕ):ℤ))).natAbs
    53≤W 3 X+52*(∑p∈marks,W p X) := by
  intro X
  have big : 256≤2^u := Nat.pow_le_pow_right (by decide : 0<2) u8
  have R:=VariableWindow.squarefree_range (le_trans (by decide : 8≤256) big) big odd sq
  change (μ s=1 ∧ (2^u)^s.totient<X ∧ 100000*X<100391*(2^u)^s.totient) ∨
    (μ s= -1 ∧ 2^u*(2^u)^s.totient<2^u*X+(2^u)^s.totient ∧
      4*2^u*X+3*(2^u)^s.totient<4*2^u*(2^u)^s.totient) at R
  simp only [←pow_mul] at R
  apply price_of_window (K:=u*s.totient) h u8 _ simple
  rcases R with ⟨_,lo,hi⟩|⟨neg,lo,hi⟩
  · exact Or.inl ⟨lo,hi⟩
  · exact Or.inr ⟨ok.resolve_left (by omega),lo,hi⟩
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

theorem family_card {W} (h : Rules W) {m : ℕ} (hm : Odd m)
    (ternary : W 3 (256^m+1)+W 3 (3^764+1)≤764)
    (simple : ∀p,p.Prime → 5≤p → W p (256^m+1)+W p (3^764+1)≤1)
    (S : Finset ℕ) (belongs : S⊆m.divisors)
    (each : ∀d∈S,(∀p,p.Prime → 5≤p → W p (block d)≤1) →
      53≤W 3 (block d)+52*(∑p∈marks,W p (block d))) : S.card≤31 := by
  classical
  let A:=256^m+1
  let D:=m.divisors
  let V (x : ℕ):=W 3 x+52*(∑p∈marks,W p x)
  have mul (x y : ℕ) (hx:x≠0) (hy:y≠0) : V (x*y)=V x+V y := by
    simp only [V,h.mult _ _ _ hx hy,sum_add_distrib,Nat.mul_add]
    omega
  have product : (∏d∈D,block d)=A := SquareIndexRange.block_product 256 hm
  have ap : A≠0 := by dsimp only [A]; positivity
  have bp (d : ℕ) (hd : d∈D) : block d≠0 :=
    Finset.prod_ne_zero_iff.mp (product.symm ▸ ap) d hd
  have dvd (d : ℕ) (hd : d∈D) : block d∣A := product ▸ dvd_prod_of_mem _ hd
  have add (T : Finset ℕ) (sub : T⊆D) : V (∏d∈T,block d)=∑d∈T,V (block d) := by
    induction T using Finset.induction_on with
    | empty => have v:=mul 1 1 (by decide) (by decide); simp at v ⊢; omega
    | insert d T off ih =>
      have inc := fun q (hq:q∈T)=>sub (mem_insert_of_mem hq)
      rw [prod_insert off,sum_insert off,mul _ _ (bp d (sub (mem_insert_self ..)))
        (prod_ne_zero_iff.mpr (fun q hq=>bp q (inc q hq))),ih inc]
  have priced (d : ℕ) (sd : d∈S) : 53≤V (block d) := by
    exact each d sd (fun p pr lb=>(weight_mono h p ap (dvd d (belongs sd))).trans
      ((Nat.le_add_right _ _).trans (simple p pr lb)))
  have sum:=sum_le_sum priced
  rw [sum_const,smul_eq_mul] at sum
  have le:=sum_le_sum_of_subset (f:=fun d=>V (block d)) belongs
  have total:=add D (fun _ i=>i)
  rw [product] at total
  have pay : S.card*53≤V A := sum.trans (le.trans_eq total.symm)
  have threeSeven:=seed_marks h (e:=764) (by decide)
  have no7 : W 7 A=0 := by have :=simple 7 (by decide) (by decide); dsimp [A]; omega
  have primes : ∀p∈marks,p.Prime ∧ 5≤p := by decide +kernel
  have s:=sum_le_sum (s:=marks.erase 7) (f:=fun p=>W p A) (g:=fun _=>1) (fun p hp=>
    (Nat.le_add_right _ _).trans (simple p (primes p (mem_of_mem_erase hp)).1 (primes p (mem_of_mem_erase hp)).2))
  have card : (marks.erase 7).card=17 := by decide
  rw [sum_const,smul_eq_mul,mul_one,card] at s
  have cap : (∑p∈marks,W p A)≤17 := by
    rw [←add_sum_erase _ (fun p=>W p A) (by decide : 7∈marks),no7,zero_add]; exact s
  change S.card*53≤W 3 A+52*(∑p∈marks,W p A) at pay
  change W 3 A+W 3 (3^764+1)≤764 at ternary
  omega

end PricedDivisors
#print axioms PricedDivisors.eval_price
#print axioms PricedDivisors.family_card


/- Cyclotomic substitution at a repeated prime. The polynomial identity uses Mathlib's
prime expansion theorem. The transport lemmas below were developed in RadicalSubstitution. In particular, radical reduction applies over every commutative ring. -/

namespace PairIndexTransport
open Polynomial UniqueFactorizationMonoid
open scoped ArithmeticFunction.Moebius

theorem expand_supported {r v : ℕ} (hv : v≠0)
    (supported : ∀p:ℕ,p.Prime → p∣v → p∣r) (R : Type*) [CommRing R] :
    expand R v (cyclotomic r R)=cyclotomic (r*v) R := by
  induction v using induction_on_primes with
  | zero => contradiction
  | one => simp
  | prime_mul p v pp ih =>
    have vp : v≠0 := right_ne_zero_of_mul hv
    have base := ih vp (fun q pq dv=>supported q pq (dv.trans (dvd_mul_left _ _)))
    have pr := supported p pp (dvd_mul_right _ _)
    rw [expand_mul,base,cyclotomic_expand_eq_cyclotomic pp (pr.trans (dvd_mul_right _ _))]
    congr 1
    ring

theorem expand_radical {d : ℕ} (hd : d≠0) (R : Type*) [CommRing R] :
    expand R (d / radical d) (cyclotomic (radical d) R)=cyclotomic d R := by
  have eq : radical d*(d/radical d)=d := Nat.mul_div_cancel' radical_dvd_self
  have dn : d/radical d≠0 := by intro h; rw [h,mul_zero] at eq; exact hd eq.symm
  have sup (p : ℕ) (pp:p.Prime) (pv:p∣d/radical d) : p∣radical d := by
    have source : p∣d := eq ▸ pv.trans (dvd_mul_left _ _)
    exact Nat.dvd_of_mem_primeFactors (by rw [Nat.primeFactors_radical]; exact pp.mem_primeFactors source hd)
  exact (expand_supported dn sup R).trans (congrArg (cyclotomic · R) eq)

theorem eval_radical {d : ℕ} (hd : d≠0) {R : Type*} [CommRing R] (x : R) :
    (cyclotomic d R).eval x = (cyclotomic (radical d) R).eval (x^(d/radical d)) := by
  rw [←expand_radical hd R,expand_eval]

theorem negative_radical {d : ℕ} (od : Odd d) {R : Type*} [CommRing R] (x : R) :
    (cyclotomic d R).eval (-x) = (cyclotomic (radical d) R).eval (-(x^(d/radical d))) := by
  have eq : radical d*(d/radical d)=d := Nat.mul_div_cancel' radical_dvd_self
  have odd := (Nat.odd_mul.mp (eq ▸ od)).2
  rw [eval_radical od.pos.ne',odd.neg_pow]

theorem two_prime_index {p q j k : ℕ} (pp:p.Prime) (pq:q.Prime) (ne:p≠q) :
    radical (p^(j+1)*q^(k+1))=p*q ∧
    (p^(j+1)*q^(k+1))/(radical (p^(j+1)*q^(k+1)))=p^j*q^k ∧
    ArithmeticFunction.moebius (p*q)=1 := by
  let cop := (Nat.coprime_primes pp pq).mpr ne
  have rad : radical (p^(j+1)*q^(k+1))=p*q := by
    rw [Nat.radical_eq_prod_primeFactors,Nat.primeFactors_mul (pow_ne_zero _ pp.ne_zero) (pow_ne_zero _ pq.ne_zero),
      Nat.primeFactors_pow _ (by omega),Nat.primeFactors_pow _ (by omega),pp.primeFactors,pq.primeFactors]
    simp [ne]
  have de : p^(j+1)*q^(k+1)=(p*q)*(p^j*q^k) := by rw [pow_succ,pow_succ]; ring
  refine ⟨rad,?_,?_⟩
  · rw [rad,de,Nat.mul_div_cancel_left _ (Nat.mul_pos pp.pos pq.pos)]
  · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime cop,
        ArithmeticFunction.moebius_apply_prime pp,ArithmeticFunction.moebius_apply_prime pq]
    decide

theorem pair_substitution {p q j k : ℕ} (pp:p.Prime) (pq:q.Prime) (ne:p≠q)
    (op:Odd p) (oq:Odd q) {R : Type*} [CommRing R] (x:R) :
    (cyclotomic (p^(j+1)*q^(k+1)) R).eval (-x) =
      (cyclotomic (p*q) R).eval (-(x^(p^j*q^k))) := by
  obtain ⟨rad,div,_⟩:=two_prime_index (j:=j) (k:=k) pp pq ne
  rw [negative_radical (op.pow.mul oq.pow) x,div,rad]

end PairIndexTransport

namespace PairIndexBudget
open FixedThreeForest FiniteEight Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def index (p q : ℕ) (a : ℕ × ℕ) := p ^ (a.1 + 1) * q ^ (a.2 + 1)

theorem index_val {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (ne : p ≠ q)
    (a : ℕ × ℕ) :
    (index p q a).factorization p = a.1 + 1 ∧
      (index p q a).factorization q = a.2 + 1 := by
  simp [index, Nat.factorization_mul (pow_ne_zero _ pp.ne_zero) (pow_ne_zero _ pq.ne_zero),
    pp.factorization_pow, pq.factorization_pow, ne, ne.symm]

theorem index_price {W} (h : Rules W) {p q : ℕ} (pp : p.Prime) (pq : q.Prime)
    (ne : p ≠ q) (op : Odd p) (oq : Odd q) (a : ℕ × ℕ)
    (simple : ∀ s, s.Prime → 5 ≤ s → W s (SquareIndex.block (index p q a)) ≤ 1) :
    53 ≤ W 3 (SquareIndex.block (index p q a)) +
      52 * ∑ s ∈ SquareIndex.marks, W s (SquareIndex.block (index p q a)) := by
  let v := p ^ a.1 * q ^ a.2
  have vp : 0 < v := Nat.mul_pos (Nat.pow_pos pp.pos) (Nat.pow_pos pq.pos)
  have mob := (PairIndexTransport.two_prime_index (j := a.1) (k := a.2) pp pq ne).2.2
  have sq : Squarefree (p*q) := moebius_ne_zero_iff_squarefree.mp (by rw [mob]; decide)
  have base : (256:ℤ)^v = ((2 ^ (8*v) : ℕ):ℤ) := by
    push_cast
    exact (pow_mul (2:ℤ) 8 v).symm
  have sub := PairIndexTransport.pair_substitution (j:=a.1) (k:=a.2) pp pq ne op oq (256:ℤ)
  change (cyclotomic (index p q a) ℤ).eval (-256) =
    (cyclotomic (p*q) ℤ).eval (-((256:ℤ)^v)) at sub
  rw [base] at sub
  have same := congrArg Int.natAbs sub
  change SquareIndex.block (index p q a) =
    ((cyclotomic (p*q) ℤ).eval (-((2 ^ (8*v) : ℕ):ℤ))).natAbs at same
  rw [same] at simple ⊢
  exact PricedDivisors.eval_price h (by omega : 8 ≤ 8*v) (op.mul oq) sq (Or.inl mob) simple

/-- Each pair of distinct prime divisors contributes a full exponent rectangle.
Only the index p*q is already among the squarefree divisors. -/
theorem family_bound {W} (h : Rules W) {m : ℕ} (hm : Odd m)
    (th : W 3 (256^m+1) + W 3 (3^764+1) ≤ 764)
    (simple : ∀ p, p.Prime → 5 ≤ p → W p (256^m+1) + W p (3^764+1) ≤ 1)
    {p q : ℕ} (ip : p ∈ m.primeFactors) (iq : q ∈ m.primeFactors) (ne : p ≠ q) :
    2^m.primeFactors.card + m.factorization p * m.factorization q ≤ 32 := by
  classical
  have pp := Nat.prime_of_mem_primeFactors ip
  have pq := Nat.prime_of_mem_primeFactors iq
  have op := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors ip)
  have oq := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors iq)
  let K := (range (m.factorization p)) ×ˢ (range (m.factorization q))
  let R := K.image (index p q)
  let S := m.divisors.filter Squarefree
  have inj : Function.Injective (index p q) := by
    intro a b hab
    obtain ⟨ap,aq⟩ := index_val pp pq ne a
    obtain ⟨bp,bq⟩ := index_val pp pq ne b
    rw [hab] at ap aq
    exact Prod.ext (by omega) (by omega)
  have rc : R.card = m.factorization p * m.factorization q := by
    rw [show R = K.image (index p q) from rfl, card_image_of_injective _ inj]
    simp [K]
  have sc : S.card = 2^m.primeFactors.card := by
    have v := congrArg Multiset.card (Nat.divisors_filter_squarefree hm.pos.ne')
    simpa only [Multiset.card_map,card_val,card_powerset,Nat.factors_eq,
      List.toFinset_coe,Nat.toFinset_factors] using v
  have subR : R ⊆ m.divisors := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp ha
    have dp := (pp.pow_dvd_iff_le_factorization hm.pos.ne').mpr (Nat.succ_le_of_lt (mem_range.mp hp))
    have dq := (pq.pow_dvd_iff_le_factorization hm.pos.ne').mpr (Nat.succ_le_of_lt (mem_range.mp hq))
    have cop := (Nat.coprime_primes pp pq).mpr ne
    exact Nat.mem_divisors.mpr ⟨((cop.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd dp dq, hm.pos.ne'⟩
  have inter : S ∩ R ⊆ {p*q} := by
    intro t ht
    obtain ⟨hs,hr⟩ := mem_inter.mp ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp hr
    have sq : Squarefree (index p q a) := (mem_filter.mp hs).2
    obtain ⟨ap,aq⟩ := index_val pp pq ne a
    have ap1 := sq.natFactorization_le_one p
    have aq1 := sq.natFactorization_le_one q
    simp [index, show a.1=0 by omega, show a.2=0 by omega]
  have upper := PricedDivisors.family_card h hm th simple (S ∪ R)
    (union_subset (filter_subset _ _) subR) (by
      intro t ht marks
      rcases mem_union.mp ht with hs | hr
      · obtain ⟨hd,sq⟩ := mem_filter.mp hs
        exact SquareIndex.local_price h (hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd)) sq marks
      · obtain ⟨a,_,rfl⟩ := mem_image.mp hr
        exact index_price h pp pq ne op oq a marks)
  have overlap := card_le_card inter
  rw [card_singleton] at overlap
  have identity := card_union_add_card_inter S R
  omega

theorem unitary_bound {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only3 : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=3) (hm : Odd m)
    (ha : padicValNat 2 n = 8*m) (he : n.factorization 3 = 764)
    {p q : ℕ} (ip : p ∈ m.primeFactors) (iq : q ∈ m.primeFactors) (ne : p ≠ q) :
    2^m.primeFactors.card + m.factorization p * m.factorization q ≤ 32 := by
  obtain ⟨W,h,th,simple⟩ := unitary_model hn only3 hm ha (by rw [he])
  rw [he] at th simple
  exact family_bound h hm th simple ip iq ne

theorem marking_bound {T : (ℕ→ℕ)→ℕ→ℕ→ℕ→ℕ}
    (rules : ∀ g b c, T g b c 2=b ∧ T g b c 3=c ∧
      (∀ x y : ℕ, x≠0 → y≠0 → T g b c (x*y)=T g b c x+T g b c y) ∧
      (∀ p : ℕ, p.Prime → 3<p → T g b c p=g p+T g b c (p+1)))
    {m : ℕ} (hm : Odd m)
    (fits : ∀ (g : ℕ→ℕ) (B c : ℕ), (∀ p, B<p → g p=0) →
      T g 0 c ((256^m+1)*(1+3^764)) ≤ 764*c + ∑ p ∈ Finset.range (B+1), g p)
    {p q : ℕ} (ip : p ∈ m.primeFactors) (iq : q ∈ m.primeFactors) (ne : p ≠ q) :
    2^m.primeFactors.card + m.factorization p * m.factorization q ≤ 32 := by
  obtain ⟨W,h,th,simple⟩ := marking_model rules hm (by decide : 764%8=4) fits
  exact family_bound h hm th simple ip iq ne

end PairIndexBudget
#print axioms PairIndexBudget.family_bound
#print axioms PairIndexBudget.unitary_bound
#print axioms PairIndexBudget.marking_bound


/- A joint bound for all two-prime cyclotomic rectangles in the exponent-764
branch. Distinct ordered choices p < q have disjoint rectangles, and at most
one member of each rectangle is squarefree. This uses the squarefree block
estimates and their credited sources from `SquareIndex` and `PairIndexBudget`. -/

namespace AllPairIndexBudget
open FixedThreeForest FiniteEight Finset PairIndexBudget

def pairs (m : ℕ) := ((m.primeFactors) ×ˢ (m.primeFactors)).filter (fun a => a.1 < a.2)

private theorem pair_mem {m : ℕ} {a : ℕ × ℕ} :
    a ∈ pairs m ↔ a.1 ∈ m.primeFactors ∧ a.2 ∈ m.primeFactors ∧ a.1 < a.2 := by
  simp [pairs, and_assoc]

private def rectangle (m : ℕ) (a : ℕ × ℕ) :=
  ((range (m.factorization a.1)) ×ˢ (range (m.factorization a.2))).image (index a.1 a.2)

private theorem prime_data {m : ℕ} {a : ℕ × ℕ} (ha : a ∈ pairs m) :
    a.1.Prime ∧ a.2.Prime ∧ a.1 ≠ a.2 := by
  obtain ⟨hp,hq,lt⟩ := pair_mem.mp ha
  exact ⟨Nat.prime_of_mem_primeFactors hp,Nat.prime_of_mem_primeFactors hq,lt.ne⟩

private theorem rectangle_card {m : ℕ} {a : ℕ × ℕ} (pair : a ∈ pairs m) :
    (rectangle m a).card = m.factorization a.1 * m.factorization a.2 := by
  obtain ⟨pp,pq,ne⟩ := prime_data pair
  have inj : Function.Injective (index a.1 a.2) := by
    intro x y h
    obtain ⟨xp,xq⟩ := index_val pp pq ne x
    obtain ⟨yp,yq⟩ := index_val pp pq ne y
    rw [h] at xp xq
    exact Prod.ext (by omega) (by omega)
  simp [rectangle,card_image_of_injective _ inj]

private theorem rectangle_subset {m : ℕ} (hm : m ≠ 0) {a : ℕ × ℕ} (pair : a ∈ pairs m) :
    rectangle m a ⊆ m.divisors := by
  obtain ⟨pp,pq,ne⟩ := prime_data pair
  intro t ht
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hq⟩ := mem_product.mp hv
  have dp := (pp.pow_dvd_iff_le_factorization hm).mpr (Nat.succ_le_of_lt (mem_range.mp hp))
  have dq := (pq.pow_dvd_iff_le_factorization hm).mpr (Nat.succ_le_of_lt (mem_range.mp hq))
  have cop := (Nat.coprime_primes pp pq).mpr ne
  exact Nat.mem_divisors.mpr ⟨((cop.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd dp dq, hm⟩

private theorem root_eq {m t : ℕ} {a : ℕ × ℕ} (pair : a ∈ pairs m)
    (ht : t ∈ rectangle m a) : UniqueFactorizationMonoid.radical t = a.1*a.2 := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp ht
  obtain ⟨pp,pq,ne⟩ := prime_data pair
  exact (PairIndexTransport.two_prime_index (j := v.1) (k := v.2) pp pq ne).1

private theorem same_pair {m t : ℕ} {a b : ℕ × ℕ} (ha : a ∈ pairs m) (hb : b ∈ pairs m)
    (hta : t ∈ rectangle m a) (htb : t ∈ rectangle m b) : a=b := by
  have eq := (root_eq ha hta).symm.trans (root_eq hb htb)
  obtain ⟨ap,aq,_⟩ := prime_data ha
  obtain ⟨bp,bq,_⟩ := prime_data hb
  have first (r : ℕ) (pr : r.Prime) (dv : r ∣ a.1*a.2) : r=b.1 ∨ r=b.2 := by
    rw [eq] at dv
    rcases pr.dvd_mul.mp dv with d|d
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pr bp).mp d)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq pr bq).mp d)
  have aa := first a.1 ap (dvd_mul_right _ _)
  have bb := first a.2 aq (dvd_mul_left _ _)
  have al := (pair_mem.mp ha).2.2
  have bl := (pair_mem.mp hb).2.2
  exact Prod.ext (by omega) (by omega)

/-- A sum over unordered pairs; the strict order keeps each support once. -/
theorem family_bound {W} (h : Rules W) {m : ℕ} (hm : Odd m)
    (th : W 3 (256^m+1) + W 3 (3^764+1) ≤ 764)
    (simple : ∀ p, p.Prime → 5 ≤ p → W p (256^m+1) + W p (3^764+1) ≤ 1) :
    2^m.primeFactors.card +
      (∑ a ∈ pairs m, m.factorization a.1 * m.factorization a.2) ≤ 31 + (pairs m).card := by
  classical
  let R := (pairs m).biUnion (rectangle m)
  let S := m.divisors.filter Squarefree
  have disjoint : ((pairs m) : Set (ℕ × ℕ)).PairwiseDisjoint (rectangle m) := by
    intro a ha b hb ne
    exact Finset.disjoint_left.mpr (fun _ atA atB => ne (same_pair ha hb atA atB))
  have rc : R.card = ∑ a ∈ pairs m, m.factorization a.1 * m.factorization a.2 := by
    rw [show R = (pairs m).biUnion (rectangle m) from rfl, card_biUnion disjoint]
    exact sum_congr rfl (fun _ ha => rectangle_card ha)
  have sc : S.card = 2^m.primeFactors.card := by
    have v := congrArg Multiset.card (Nat.divisors_filter_squarefree hm.pos.ne')
    simpa only [Multiset.card_map,card_val,card_powerset,Nat.factors_eq,
      List.toFinset_coe,Nat.toFinset_factors] using v
  have subR : R ⊆ m.divisors := by
    intro t ht
    obtain ⟨a,ha,atA⟩ := mem_biUnion.mp ht
    exact rectangle_subset hm.pos.ne' ha atA
  have inter : S ∩ R ⊆ (pairs m).image (fun a => a.1*a.2) := by
    intro t ht
    obtain ⟨hs,hr⟩ := mem_inter.mp ht
    obtain ⟨a,ha,atA⟩ := mem_biUnion.mp hr
    obtain ⟨v,_,rfl⟩ := mem_image.mp atA
    have sq : Squarefree (index a.1 a.2 v) := (mem_filter.mp hs).2
    obtain ⟨pp,pq,ne⟩ := prime_data ha
    obtain ⟨ap,aq⟩ := index_val pp pq ne v
    have ap1 := sq.natFactorization_le_one a.1
    have aq1 := sq.natFactorization_le_one a.2
    exact mem_image.mpr ⟨a,ha,by simp [index,show v.1=0 by omega,show v.2=0 by omega]⟩
  have upper := PricedDivisors.family_card h hm th simple (S ∪ R)
    (union_subset (filter_subset _ _) subR) (by
      intro t ht marks
      rcases mem_union.mp ht with hs | hr
      · obtain ⟨hd,sq⟩ := mem_filter.mp hs
        exact SquareIndex.local_price h (hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd)) sq marks
      · obtain ⟨a,ha,atA⟩ := mem_biUnion.mp hr
        obtain ⟨v,_,rfl⟩ := mem_image.mp atA
        obtain ⟨pp,pq,ne⟩ := prime_data ha
        obtain ⟨hp,hq,_⟩ := pair_mem.mp ha
        exact index_price h pp pq ne (hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
          (hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)) v marks)
  have overlap : (S∩R).card ≤ (pairs m).card := (card_le_card inter).trans card_image_le
  have identity := card_union_add_card_inter S R
  omega

theorem unitary_bound {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only3 : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=3) (hm : Odd m)
    (ha : padicValNat 2 n=8*m) (he : n.factorization 3=764) :
    2^m.primeFactors.card + (∑ a ∈ pairs m, m.factorization a.1 * m.factorization a.2) ≤
      31 + (pairs m).card := by
  obtain ⟨W,h,th,simple⟩ := unitary_model hn only3 hm ha (by rw [he])
  rw [he] at th simple
  exact family_bound h hm th simple

theorem marking_bound {T : (ℕ→ℕ)→ℕ→ℕ→ℕ→ℕ}
    (rules : ∀ g b c, T g b c 2=b ∧ T g b c 3=c ∧
      (∀ x y : ℕ, x≠0 → y≠0 → T g b c (x*y)=T g b c x+T g b c y) ∧
      (∀ p : ℕ, p.Prime → 3<p → T g b c p=g p+T g b c (p+1)))
    {m : ℕ} (hm : Odd m)
    (fits : ∀ (g : ℕ→ℕ) (B c : ℕ), (∀ p, B<p → g p=0) →
      T g 0 c ((256^m+1)*(1+3^764)) ≤ 764*c + ∑ p ∈ Finset.range (B+1), g p) :
    2^m.primeFactors.card + (∑ a ∈ pairs m, m.factorization a.1 * m.factorization a.2) ≤
      31 + (pairs m).card := by
  obtain ⟨W,h,th,simple⟩ := marking_model rules hm (by decide : 764%8=4) fits
  exact family_bound h hm th simple

end AllPairIndexBudget
#print axioms AllPairIndexBudget.family_bound
#print axioms AllPairIndexBudget.unitary_bound
#print axioms AllPairIndexBudget.marking_bound


/- The unordered pair budget bounds the total excess above the squarefree
kernel. Each excess at one prime occurs once for every other prime. -/

namespace PairMultiplicityBounds
open Finset FiniteEight FixedThreeForest AllPairIndexBudget

private theorem factor_sum (m : ℕ) :
    m.primeFactorsList.length = ∑ p ∈ m.primeFactors, m.factorization p := by
  rw [←ArithmeticFunction.cardFactors_apply,ArithmeticFunction.cardFactors_eq_sum_factorization]
  rfl

private theorem incidence (K : Finset ℕ) (w : ℕ → ℕ) :
    (∑ a ∈ ((K ×ˢ K).filter (fun a => a.1 < a.2)), (w a.1 + w a.2)) =
      (K.card - 1) * ∑ p ∈ K, w p := by
  have row (p : ℕ) (hp : p ∈ K) :
      (∑ q ∈ K, if q ≠ p then w p else 0) = (K.card-1) * w p := by
    have eqr : K.filter (fun q => q ≠ p) = K.erase p := by
      ext q
      simp [and_comm]
    rw [← sum_filter,eqr,sum_const,card_erase_of_mem hp,smul_eq_mul]
  rw [sum_add_distrib,sum_filter,sum_filter,sum_product,sum_product]
  rw [Finset.sum_comm (f:=fun p q => if p<q then w q else 0)]
  rw [←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [←sum_add_distrib,←row p hp]
  apply sum_congr rfl
  intro q _
  rcases lt_trichotomy p q with h | rfl | h
  · simp [h,not_lt_of_ge h.le,h.ne.symm]
  · simp
  · simp [h,not_lt_of_ge h.le,h.ne]

theorem excess_bound {W} (h : Rules W) {m : ℕ} (hm : Odd m)
    (th : W 3 (256^m+1)+W 3 (3^764+1) ≤ 764)
    (simple : ∀ p, p.Prime → 5 ≤ p → W p (256^m+1)+W p (3^764+1) ≤ 1) :
    2^m.primeFactors.card + (m.primeFactors.card-1) *
      (m.primeFactorsList.length-m.primeFactors.card) ≤ 31 := by
  let K := m.primeFactors
  let w (p : ℕ) := m.factorization p - 1
  have active (p : ℕ) (hp : p ∈ K) : 1 + w p = m.factorization p := by
    have nz : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    dsimp [w]
    omega
  have lower (a : ℕ × ℕ) (ha : a ∈ pairs m) :
      1 + (w a.1 + w a.2) ≤ m.factorization a.1 * m.factorization a.2 := by
    obtain ⟨ip,iq⟩ := mem_product.mp (mem_filter.mp ha).1
    rw [← active a.1 ip, ← active a.2 iq]
    nlinarith only [Nat.zero_le (w a.1 * w a.2)]
  have sum := sum_le_sum lower
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at sum
  have inc := incidence K w
  change (∑ a ∈ pairs m, (w a.1 + w a.2)) = (K.card-1)*(∑p∈K,w p) at inc
  have total : m.primeFactorsList.length = K.card + ∑p∈K,w p :=
    calc
      _ = ∑p∈K,m.factorization p := factor_sum m
      _ = ∑p∈K,(1+w p) := sum_congr rfl (fun p hp => (active p hp).symm)
      _ = _ := by simp [sum_add_distrib]
  have exactExcess : m.primeFactorsList.length - K.card = ∑p∈K,w p := by omega
  have budget := AllPairIndexBudget.family_bound h hm th simple
  change 2^K.card + _ ≤ _ at budget
  change 2^K.card + (K.card-1)*(m.primeFactorsList.length-K.card) ≤ 31
  rw [exactExcess]
  rw [sum_add_distrib] at inc
  omega

private theorem two_bounds {m : ℕ} (card : m.primeFactors.card=2) (off : ¬3 ∣ m)
    (cost : (∑p∈m.primeFactors,stages p (m.factorization p)) ≤ 18)
    (pair : ∀{p q : ℕ}, p∈m.primeFactors → q∈m.primeFactors → p≠q →
      2^m.primeFactors.card + m.factorization p * m.factorization q ≤ 32) :
    m.primeFactorsList.length ≤ 27 := by
  obtain ⟨p,q,ne,eq⟩ := card_eq_two.mp card
  have ip : p∈m.primeFactors := by simp [eq]
  have iq : q∈m.primeFactors := by simp [eq]
  have product := pair ip iq ne
  rw [card] at product
  norm_num at product
  let x := m.factorization p
  let y := m.factorization q
  have px : x ≠ 0 := Finsupp.mem_support_iff.mp ip
  have py : y ≠ 0 := Finsupp.mem_support_iff.mp iq
  have count (r : ℕ) (ir : r ∈ m.primeFactors) : 2*m.factorization r ≤ 3*stages r (m.factorization r)+1 := by
    have u := count_le (e:=m.factorization r) (show ¬3 ∣ r from
      fun d => off (d.trans (Nat.dvd_of_mem_primeFactors ir)))
    rw [lower_count] at u
    split_ifs at u <;> omega
  have xp := count _ ip
  have xq := count _ iq
  have size : m.primeFactorsList.length = x+y := by
    rw [factor_sum,eq,Finset.sum_pair ne]
  rw [eq, Finset.sum_pair ne] at cost
  change 2*x ≤ 3*stages p x+1 at xp
  change 2*y ≤ 3*stages q y+1 at xq
  change stages p x + stages q y ≤ 18 at cost
  have prod : x*y ≤ 28 := by change _ + x*y ≤ _ at product; omega
  by_cases bx : x<2
  · omega
  by_cases byy : y<2
  · omega
  obtain ⟨a,aa⟩ : ∃a:ℕ,x=a+2 := ⟨x-2,by omega⟩
  obtain ⟨b,bb⟩ : ∃b:ℕ,y=b+2 := ⟨y-2,by omega⟩
  rw [aa,bb] at prod size
  nlinarith only [prod,size,Nat.zero_le (a*b)]

theorem all_limits {W} (h : Rules W) {m : ℕ} (hm : Odd m)
    (th : W 3 (256^m+1)+W 3 (3^764+1) ≤ 764)
    (simple : ∀ p, p.Prime → 5 ≤ p → W p (256^m+1)+W p (3^764+1) ≤ 1) :
    m.primeFactorsList.length ≤ 27 ∧ (m.primeFactors.card = 3 → m.primeFactorsList.length ≤ 14) ∧
      (m.primeFactors.card = 4 → m.primeFactorsList.length ≤ 9) := by
  have budget := excess_bound h hm th simple
  have three (c : m.primeFactors.card=3) : m.primeFactorsList.length≤14 := by rw [c] at budget; omega
  have four (c : m.primeFactors.card=4) : m.primeFactorsList.length≤9 := by rw [c] at budget; omega
  refine ⟨?_,three,four⟩
  obtain ⟨off,cost⟩ := DistinctStageInventory.stages18 hm h th simple
  have support := SquareIndex.distinct_four h hm th simple
  interval_cases card : m.primeFactors.card
  · have empty := card_eq_zero.mp card
    rw [factor_sum,empty]
    simp
  · obtain ⟨p,eq⟩ := card_eq_one.mp card
    have hp := (DistinctStageInventory.size off cost).2.2 p (show p∈m.primeFactors by simp [eq])
    rw [factor_sum,eq,sum_singleton]
    exact hp.1
  · exact two_bounds card off cost (fun hp hq ne => PairIndexBudget.family_bound h hm th simple hp hq ne)
  · exact (three rfl).trans (by decide)
  · exact (four rfl).trans (by decide)

theorem unitary_limits {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only3 : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=3) (hm : Odd m)
    (ha : padicValNat 2 n=8*m) (he : n.factorization 3=764) :
    m.primeFactorsList.length ≤ 27 ∧ (m.primeFactors.card = 3 → m.primeFactorsList.length ≤ 14) ∧
      (m.primeFactors.card = 4 → m.primeFactorsList.length ≤ 9) := by
  obtain ⟨W,h,th,simple⟩ := unitary_model hn only3 hm ha (by rw [he])
  rw [he] at th simple
  exact all_limits h hm th simple

theorem marking_limits {T : (ℕ→ℕ)→ℕ→ℕ→ℕ→ℕ}
    (rules : ∀ g b c, T g b c 2=b ∧ T g b c 3=c ∧
      (∀ x y : ℕ, x≠0 → y≠0 → T g b c (x*y)=T g b c x+T g b c y) ∧
      (∀ p : ℕ, p.Prime → 3<p → T g b c p=g p+T g b c (p+1)))
    {m : ℕ} (hm : Odd m)
    (fits : ∀ (g : ℕ→ℕ) (B c : ℕ), (∀ p,B<p → g p=0) →
      T g 0 c ((256^m+1)*(1+3^764)) ≤ 764*c + ∑ p ∈ Finset.range (B+1), g p) :
    m.primeFactorsList.length ≤ 27 ∧ (m.primeFactors.card = 3 → m.primeFactorsList.length ≤ 14) ∧
      (m.primeFactors.card = 4 → m.primeFactorsList.length ≤ 9) := by
  obtain ⟨W,h,th,simple⟩ := marking_model rules hm (by decide : 764%8=4) fits
  exact all_limits h hm th simple

end PairMultiplicityBounds
#print axioms PairMultiplicityBounds.excess_bound
#print axioms PairMultiplicityBounds.unitary_limits
#print axioms PairMultiplicityBounds.marking_limits

/- The cofactor (3^764+1)/82 consumes at least five units of the combined
ternary and marked-prime weight. This lowers PricedDivisors.family_card
from 31 to 30 in the exponent-764 branch. We use the closed-support
identity of DistinctStageInventory and the smooth-successor estimates from
ScarceMillion and ChargedSmoothTail. -/

namespace CofactorFamily30
open FixedThreeForest Finset FiniteEight PricedDivisors

def C : ℕ := (3^764+1)/82
private theorem splitC : 3^764+1=82*C := by decide +kernel
private theorem posC : 0<C := by decide +kernel
private def level (c : ℕ) : ℕ := [1205,1203,1202,1200,1199][c]!

private theorem cuts : ∀i:Fin 5,2^(level i.val-1)*3^i.val < C ∧
    PricedDivisors.tail*PricedDivisors.step^i.val*C < (2:ℚ)^(level i.val)*3^i.val := by decide +kernel

theorem cofactor_price {W} (h : Rules W)
    (simple : ∀p,p.Prime → 5≤p → W p C≤1) :
    5≤W 3 C+52*(∑p∈marks,W p C) := by
  classical
  obtain ⟨P,pr,bal⟩ := DistinctStageInventory.closed h posC simple
  by_cases hit : ∃p∈P,p∈marks
  · obtain ⟨p,hp,inside⟩ := hit
    have s := single_le_sum (f:=fun q=>W q C) (fun _ _=>Nat.zero_le _) inside
    have seen := (pr p hp).2.2
    omega
  have far (q : ℕ) (hq : q∈P) (smooth : ChargedSmoothTail.smoothSuccessor q) : 2591≤q := by
    by_contra! small
    have qin:=ScarceMillion.small_complete (pr q hq).1 (pr q hq).2.1 (by omega) (fun p hp=>
      smooth p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    have list : ∀q∈ScarceMillion.allSmooth,q<2591 → q∈marks := by decide +kernel
    exact hit ⟨q,hq,list q qin small⟩
  have weight : ChargedSmoothTail.weight 2591=PricedDivisors.step := by
    norm_num [ChargedSmoothTail.weight,PricedDivisors.step,SquareIndex.step]
  let t:=W 2 C
  let c:=W 3 C
  have mass : C≤2^t*3^c := mass_ge h posC
  have ub:=ChargedSmoothTail.cutoff posC (fun p hp=>⟨(pr p hp).1,(pr p hp).2.1⟩) bal (by decide : 128≤2591) far
  have up := (div_le_iff₀ (by exact_mod_cast posC : (0:ℚ)<C)).mp ub
  push_cast at up
  rw [weight] at up
  change (2:ℚ)^t*3^c ≤ PricedDivisors.tail*PricedDivisors.step^c*C at up
  suffices 5≤c by change 5≤c+_; omega
  by_contra! low
  obtain ⟨prior,sep⟩ := cuts ⟨c,low⟩
  change 2^(level c-1)*3^c < C at prior
  change PricedDivisors.tail*PricedDivisors.step^c*C < (2:ℚ)^(level c)*3^c at sep
  have ht : level c≤t := by
    by_contra! rev
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show t≤level c-1 by omega)
    exact (not_lt_of_ge (mass.trans (Nat.mul_le_mul_right _ le))) prior
  have le := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ht
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right le (by positivity : 0≤(3:ℚ)^c)).trans up)) sep

private theorem marks82 {W} (h : Rules W) : 1≤W 3 82 ∧ 1≤W 7 82 := by
  have self7 := h.shift 7 7 (by decide) (by decide)
  have self3 := h.three 3
  have via (p : ℕ) (div : p∣42) (self : 1≤W p p) : 1≤W p 82 := by
    have v:=weight_mono h p (by decide : 42≠0) div
    have q:=h.shift p 41 (by decide) (by decide)
    have r:=weight_mono h p (by decide : 82≠0) (by decide : 41∣82)
    change W p 41=W p 42+_ at q
    omega
  exact ⟨via 3 (by decide) (by simpa using self3.ge),via 7 (by decide) (by simp at self7; omega)⟩

theorem family_card {W} (h : Rules W) {m : ℕ} (hm : Odd m)
    (ternary : W 3 (256^m+1)+W 3 (3^764+1)≤764)
    (simple : ∀p,p.Prime → 5≤p → W p (256^m+1)+W p (3^764+1)≤1)
    (S : Finset ℕ) (belongs : S⊆m.divisors)
    (each : ∀d∈S,(∀p,p.Prime → 5≤p → W p (block d)≤1) →
      53≤W 3 (block d)+52*(∑p∈marks,W p (block d))) : S.card≤30 := by
  classical
  let A:=256^m+1
  let D:=m.divisors
  let V (x : ℕ):=W 3 x+52*(∑p∈marks,W p x)
  have mul (x y : ℕ) (hx:x≠0) (hy:y≠0) : V (x*y)=V x+V y := by
    simp only [V,h.mult _ _ _ hx hy,sum_add_distrib,Nat.mul_add]
    omega
  have product : (∏d∈D,block d)=A := SquareIndexRange.block_product 256 hm
  have ap : A≠0 := by dsimp only [A]; positivity
  have bp (d : ℕ) (hd : d∈D) : block d≠0 :=
    Finset.prod_ne_zero_iff.mp (product.symm ▸ ap) d hd
  have dvd (d : ℕ) (hd : d∈D) : block d∣A := product ▸ dvd_prod_of_mem _ hd
  have add (T : Finset ℕ) (sub : T⊆D) : V (∏d∈T,block d)=∑d∈T,V (block d) := by
    induction T using Finset.induction_on with
    | empty => have v:=mul 1 1 (by decide) (by decide); simp at v ⊢; omega
    | insert d T off ih =>
      have inc := fun q (hq:q∈T)=>sub (mem_insert_of_mem hq)
      rw [prod_insert off,sum_insert off,mul _ _ (bp d (sub (mem_insert_self ..)))
        (prod_ne_zero_iff.mpr (fun q hq=>bp q (inc q hq))),ih inc]
  have priced (d : ℕ) (sd : d∈S) : 53≤V (block d) := by
    exact each d sd (fun p pr lb=>(weight_mono h p ap (dvd d (belongs sd))).trans
      ((Nat.le_add_right _ _).trans (simple p pr lb)))
  have sum:=sum_le_sum priced
  rw [sum_const,smul_eq_mul] at sum
  have le:=sum_le_sum_of_subset (f:=fun d=>V (block d)) belongs
  have total:=add D (fun _ i=>i)
  rw [product] at total
  have pay : S.card*53≤V A := sum.trans (le.trans_eq total.symm)
  have weight (p : ℕ) : W p (3^764+1)=W p 82+W p C := by
    rw [splitC,h.mult p 82 C (by decide) posC.ne']
  have primes : ∀p∈marks,p.Prime ∧ 5≤p := by decide +kernel
  have single (p:ℕ) (pp:p.Prime) (lb:5≤p) : W p A+W p 82+W p C≤1 := by
    have v := simple p pp lb
    rw [weight] at v
    change W p A+_≤1 at v
    omega
  have sumcap:=sum_le_sum (s:=marks) (fun p hp=>single p (primes p hp).1 (primes p hp).2)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,show marks.card=18 by decide] at sumcap
  have s7:=single_le_sum (f:=fun q=>W q 82) (fun _ _=>Nat.zero_le _) (by decide : 7∈marks)
  have ⟨w3,w7⟩:=marks82 h
  have price:=cofactor_price h (fun p pp lb=>by have :=single p pp lb; omega)
  rw [weight] at ternary
  change W 3 A+_≤764 at ternary
  change S.card*53≤W 3 A+52*(∑p∈marks,W p A) at pay
  omega

end CofactorFamily30
#print axioms CofactorFamily30.cofactor_price
#print axioms CofactorFamily30.family_card

/- Count three sets of priced cyclotomic indices simultaneously: the
squarefree divisors, all two-prime rectangles from AllPairIndexBudget, and
the prime powers counted by DistinctStageInventory. The latter intersect
the squarefree family only at primes and never intersect a rectangle. -/

namespace JointStageBudget
open FixedThreeForest FiniteEight Finset PairIndexBudget AllPairIndexBudget Polynomial

def stageIndex (i : DistinctStageInventory.Stage) := i.1^(i.2+1)

private theorem stage_radical {p:ℕ} (pp : p.Prime) (j : ℕ) :
    UniqueFactorizationMonoid.radical (p^(j+1))=p := by
  rw [Nat.radical_eq_prod_primeFactors,Nat.primeFactors_pow _ (by omega),pp.primeFactors]
  simp

private theorem stage_price {W} (h : Rules W) {p:ℕ} (pp:p.Prime) (op:Odd p) (j : ℕ)
    (bad : ¬(8*p^j+1).Prime)
    (simple : ∀s,s.Prime → 5 ≤ s → W s (SquareIndex.block (p^(j+1)))≤1) :
    53 ≤ W 3 (SquareIndex.block (p^(j+1)))+
      52*∑s∈SquareIndex.marks,W s (SquareIndex.block (p^(j+1))) := by
  have sub := PairIndexTransport.negative_radical (op.pow (n:=j+1)) (256:ℤ)
  have divide : p^(j+1)/p=p^j := by rw [pow_succ,Nat.mul_div_cancel _ pp.pos]
  rw [stage_radical pp j,divide] at sub
  have base : (256:ℤ)^(p^j) = ((2^(8*p^j) : ℕ):ℤ) := by
    push_cast
    exact (pow_mul (2:ℤ) 8 (p^j)).symm
  rw [base] at sub
  have same := congrArg Int.natAbs sub
  change SquareIndex.block (p^(j+1))=((cyclotomic p ℤ).eval (-((2^(8*p^j):ℕ):ℤ))).natAbs at same
  rw [same] at simple ⊢
  have positive : 0<p^j := Nat.pow_pos pp.pos
  exact PricedDivisors.eval_price h (by omega : 8≤8*p^j) op pp.squarefree (Or.inr bad) simple

private theorem stage_inj (m : ℕ) : Set.InjOn stageIndex (DistinctStageInventory.indices m) := by
  intro i hi j hj eq
  obtain ⟨pi,_⟩:=mem_sigma.mp hi
  obtain ⟨qj,_⟩:=mem_sigma.mp hj
  have pp:=Nat.prime_of_mem_primeFactors pi
  have qp:=Nat.prime_of_mem_primeFactors qj
  have rad:=congrArg UniqueFactorizationMonoid.radical eq
  change UniqueFactorizationMonoid.radical (i.1^(i.2+1))=UniqueFactorizationMonoid.radical (j.1^(j.2+1)) at rad
  rw [stage_radical pp,stage_radical qp] at rad
  obtain ⟨p,a⟩:=i
  obtain ⟨q,b⟩:=j
  change p=q at rad
  subst q
  change p^(a+1)=p^(b+1) at eq
  have ex := (pow_right_injective₀ pp.pos pp.ne_one) eq
  have hab : a=b := by omega
  subst b
  rfl

private theorem pair_mem {m : ℕ} {a : ℕ × ℕ} :
    a ∈ pairs m ↔ a.1 ∈ m.primeFactors ∧ a.2 ∈ m.primeFactors ∧ a.1 < a.2 := by
  simp [pairs, and_assoc]

private def rectangle (m : ℕ) (a : ℕ × ℕ) :=
  ((range (m.factorization a.1)) ×ˢ (range (m.factorization a.2))).image (index a.1 a.2)

private theorem prime_data {m : ℕ} {a : ℕ × ℕ} (ha : a ∈ pairs m) :
    a.1.Prime ∧ a.2.Prime ∧ a.1 ≠ a.2 := by
  obtain ⟨hp,hq,lt⟩ := pair_mem.mp ha
  exact ⟨Nat.prime_of_mem_primeFactors hp,Nat.prime_of_mem_primeFactors hq,lt.ne⟩

private theorem rectangle_card {m : ℕ} {a : ℕ × ℕ} (pair : a ∈ pairs m) :
    (rectangle m a).card = m.factorization a.1 * m.factorization a.2 := by
  obtain ⟨pp,pq,ne⟩ := prime_data pair
  have inj : Function.Injective (index a.1 a.2) := by
    intro x y h
    obtain ⟨xp,xq⟩ := index_val pp pq ne x
    obtain ⟨yp,yq⟩ := index_val pp pq ne y
    rw [h] at xp xq
    exact Prod.ext (by omega) (by omega)
  simp [rectangle,card_image_of_injective _ inj]

private theorem rectangle_subset {m : ℕ} (hm : m ≠ 0) {a : ℕ × ℕ} (pair : a ∈ pairs m) :
    rectangle m a ⊆ m.divisors := by
  obtain ⟨pp,pq,ne⟩ := prime_data pair
  intro t ht
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
  obtain ⟨hp,hq⟩ := mem_product.mp hv
  have dp := (pp.pow_dvd_iff_le_factorization hm).mpr (Nat.succ_le_of_lt (mem_range.mp hp))
  have dq := (pq.pow_dvd_iff_le_factorization hm).mpr (Nat.succ_le_of_lt (mem_range.mp hq))
  have cop := (Nat.coprime_primes pp pq).mpr ne
  exact Nat.mem_divisors.mpr ⟨((cop.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd dp dq, hm⟩

private theorem root_eq {m t : ℕ} {a : ℕ × ℕ} (pair : a ∈ pairs m)
    (ht : t ∈ rectangle m a) : UniqueFactorizationMonoid.radical t = a.1*a.2 := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp ht
  obtain ⟨pp,pq,ne⟩ := prime_data pair
  exact (PairIndexTransport.two_prime_index (j := v.1) (k := v.2) pp pq ne).1

private theorem same_pair {m t : ℕ} {a b : ℕ × ℕ} (ha : a ∈ pairs m) (hb : b ∈ pairs m)
    (hta : t ∈ rectangle m a) (htb : t ∈ rectangle m b) : a=b := by
  have eq := (root_eq ha hta).symm.trans (root_eq hb htb)
  obtain ⟨ap,aq,_⟩ := prime_data ha
  obtain ⟨bp,bq,_⟩ := prime_data hb
  have first (r : ℕ) (pr : r.Prime) (dv : r ∣ a.1*a.2) : r=b.1 ∨ r=b.2 := by
    rw [eq] at dv
    rcases pr.dvd_mul.mp dv with d|d
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pr bp).mp d)
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq pr bq).mp d)
  have aa := first a.1 ap (dvd_mul_right _ _)
  have bb := first a.2 aq (dvd_mul_left _ _)
  have al := (pair_mem.mp ha).2.2
  have bl := (pair_mem.mp hb).2.2
  exact Prod.ext (by omega) (by omega)

/-- A sum over unordered pairs; the strict order keeps each support once. -/
theorem family_with_stages {W} (h : Rules W) {m : ℕ} (hm : Odd m)
    (th : W 3 (256^m+1) + W 3 (3^764+1) ≤ 764)
    (simple : ∀ p, p.Prime → 5 ≤ p → W p (256^m+1) + W p (3^764+1) ≤ 1) :
    2^m.primeFactors.card +
      (∑ a ∈ pairs m, m.factorization a.1 * m.factorization a.2) +
      (∑p∈m.primeFactors,stages p (m.factorization p)) ≤ 30 + (pairs m).card + m.primeFactors.card := by
  classical
  let R := (pairs m).biUnion (rectangle m)
  let S := m.divisors.filter Squarefree
  have disjoint : ((pairs m) : Set (ℕ × ℕ)).PairwiseDisjoint (rectangle m) := by
    intro a ha b hb ne
    exact Finset.disjoint_left.mpr (fun _ atA atB => ne (same_pair ha hb atA atB))
  have rc : R.card = ∑ a ∈ pairs m, m.factorization a.1 * m.factorization a.2 := by
    rw [show R = (pairs m).biUnion (rectangle m) from rfl, card_biUnion disjoint]
    exact sum_congr rfl (fun _ ha => rectangle_card ha)
  have sc : S.card = 2^m.primeFactors.card := by
    have v := congrArg Multiset.card (Nat.divisors_filter_squarefree hm.pos.ne')
    simpa only [Multiset.card_map,card_val,card_powerset,Nat.factors_eq,
      List.toFinset_coe,Nat.toFinset_factors] using v
  have subR : R ⊆ m.divisors := by
    intro t ht
    obtain ⟨a,ha,atA⟩ := mem_biUnion.mp ht
    exact rectangle_subset hm.pos.ne' ha atA
  have inter : S ∩ R ⊆ (pairs m).image (fun a => a.1*a.2) := by
    intro t ht
    obtain ⟨hs,hr⟩ := mem_inter.mp ht
    obtain ⟨a,ha,atA⟩ := mem_biUnion.mp hr
    obtain ⟨v,_,rfl⟩ := mem_image.mp atA
    have sq : Squarefree (index a.1 a.2 v) := (mem_filter.mp hs).2
    obtain ⟨pp,pq,ne⟩ := prime_data ha
    obtain ⟨ap,aq⟩ := index_val pp pq ne v
    have ap1 := sq.natFactorization_le_one a.1
    have aq1 := sq.natFactorization_le_one a.2
    exact mem_image.mpr ⟨a,ha,by simp [index,show v.1=0 by omega,show v.2=0 by omega]⟩
  have priced (t : ℕ) (ht : t∈S∪R) (marks : ∀s,s.Prime → 5 ≤ s → W s (SquareIndex.block t)≤1) :
      53 ≤ W 3 (SquareIndex.block t)+52*∑s∈SquareIndex.marks,W s (SquareIndex.block t) := by
      rcases mem_union.mp ht with hs | hr
      · obtain ⟨hd,sq⟩ := mem_filter.mp hs
        exact SquareIndex.local_price h (hm.of_dvd_nat (Nat.dvd_of_mem_divisors hd)) sq marks
      · obtain ⟨a,ha,atA⟩ := mem_biUnion.mp hr
        obtain ⟨v,_,rfl⟩ := mem_image.mp atA
        obtain ⟨pp,pq,ne⟩ := prime_data ha
        obtain ⟨hp,hq,_⟩ := pair_mem.mp ha
        exact index_price h pp pq ne (hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
          (hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)) v marks
  let L := (DistinctStageInventory.indices m).image stageIndex
  have cardL : L.card=∑p∈m.primeFactors,stages p (m.factorization p) :=
    (card_image_of_injOn (stage_inj m)).trans (DistinctStageInventory.indices_count m)
  have subL : L⊆m.divisors := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨ip,jj⟩ := mem_sigma.mp hi
    exact Nat.mem_divisors.mpr ⟨((Nat.prime_of_mem_primeFactors ip).pow_dvd_iff_le_factorization hm.pos.ne').mpr
      (Nat.succ_le_of_lt (mem_range.mp (mem_filter.mp jj).1)),hm.pos.ne'⟩
  have interL : (S∪R)∩L⊆m.primeFactors := by
    intro t ht
    obtain ⟨old,hl⟩:=mem_inter.mp ht
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hl
    obtain ⟨ip,_⟩:=mem_sigma.mp hi
    have pp:=Nat.prime_of_mem_primeFactors ip
    rcases mem_union.mp old with hs|hr
    · have val:=(mem_filter.mp hs).2.natFactorization_le_one i.1
      simp only [stageIndex,pp.factorization_pow,Finsupp.single_eq_same] at val
      simp only [stageIndex,show i.2=0 by omega,zero_add,pow_one]
      exact ip
    · obtain ⟨a,ha,atA⟩:=mem_biUnion.mp hr
      have eq:=root_eq ha atA
      change UniqueFactorizationMonoid.radical (i.1^(i.2+1))=a.1*a.2 at eq
      rw [stage_radical pp i.2] at eq
      obtain ⟨ap,aq,_⟩:=prime_data ha
      exact False.elim ((Nat.not_prime_mul ap.ne_one aq.ne_one) (eq ▸ pp))
  have final := CofactorFamily30.family_card h hm th simple ((S∪R)∪L)
    (union_subset (union_subset (filter_subset _ _) subR) subL) (by
      intro t ht simpleT
      rcases mem_union.mp ht with old|hl
      · exact priced t old simpleT
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hl
        obtain ⟨ip,jj⟩ := mem_sigma.mp hi
        exact stage_price h (Nat.prime_of_mem_primeFactors ip)
          (hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors ip)) i.2 (mem_filter.mp jj).2 simpleT)
  have newer := card_union_add_card_inter (S∪R) L
  have loss := card_le_card interL
  have overlap : (S∩R).card ≤ (pairs m).card := (card_le_card inter).trans card_image_le
  have identity := card_union_add_card_inter S R
  omega


end JointStageBudget
#print axioms JointStageBudget.family_with_stages

/- Exact support-size bounds for the union of priced squarefree indices,
single-prime stages, and two-prime rectangles. The finite arithmetic only
uses the proven lower count for single-prime stages. -/

namespace JointStageLimits
open FixedThreeForest FiniteEight Finset AllPairIndexBudget

private def pairMass (K : Finset ℕ) (w : ℕ→ℕ) :=
  ∑a ∈ ((K×ˢK).filter (fun a=>a.1<a.2)), w a.1*w a.2

private theorem pair_insert (K : Finset ℕ) (w : ℕ→ℕ) {x:ℕ} (off : x∉K) :
    pairMass (insert x K) w = pairMass K w + w x * ∑q∈K,w q := by
  have cross : (∑q∈K,if x<q then w x*w q else 0)+(∑q∈K,if q<x then w q*w x else 0)
      =w x*∑q∈K,w q := by
    rw [←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro q hq
    rcases lt_trichotomy x q with lt|rfl|gt
    · simp [lt,not_lt_of_ge lt.le]
    · exact False.elim (off hq)
    · simp [gt,not_lt_of_ge gt.le,Nat.mul_comm]
  simp only [pairMass,sum_filter,sum_product,sum_insert off,lt_irrefl,if_false,zero_add,sum_add_distrib]
  omega

private theorem pair_single (x : ℕ) (w : ℕ→ℕ) : pairMass {x} w=0 := by simp [pairMass]

private def lower (e : ℕ) := 4*(e/6)+e%6-(if 2≤e%6 then 1 else 0)

private theorem price {p e : ℕ} (off : ¬3∣p) : lower e ≤ stages p e := by
  have le:=count_le (e:=e) off
  rw [lower_count] at le
  unfold lower
  split_ifs at * <;> omega

private theorem factor_sum (m : ℕ) :
    m.primeFactorsList.length=∑p∈m.primeFactors,m.factorization p := by
  rw [←ArithmeticFunction.cardFactors_apply,ArithmeticFunction.cardFactors_eq_sum_factorization]
  rfl

private theorem table2 : ∀(x y : Fin 28), 0<x.val → 0<y.val →
    4+(x.val*y.val)+(lower x.val+lower y.val)≤33 → x.val+y.val≤17 := by decide +kernel

private theorem table3 : ∀(x y z : Fin 15), 0<x.val → 0<y.val → 0<z.val →
    8+(x.val*y.val+x.val*z.val+y.val*z.val)+(lower x.val+lower y.val+lower z.val)≤36 → x.val+y.val+z.val≤11 := by decide +kernel

private theorem table4 : ∀(x y z w : Fin 10), 0<x.val → 0<y.val → 0<z.val → 0<w.val →
    16+(x.val*y.val+x.val*z.val+x.val*w.val+y.val*z.val+y.val*w.val+z.val*w.val)+(lower x.val+lower y.val+lower z.val+lower w.val)≤40 → x.val+y.val+z.val+w.val≤7 := by decide +kernel

theorem limits {W} (h : Rules W) {m : ℕ} (hm : Odd m)
    (th : W 3 (256^m+1)+W 3 (3^764+1)≤764)
    (simple : ∀p,p.Prime → 5≤p → W p (256^m+1)+W p (3^764+1)≤1) :
    (m.primeFactors.card=2 → m.primeFactorsList.length≤17) ∧
    (m.primeFactors.card=3 → m.primeFactorsList.length≤11) ∧
    (m.primeFactors.card=4 → m.primeFactorsList.length≤7) := by
  have ⟨off,_⟩:=DistinctStageInventory.stages18 hm h th simple
  let K:=m.primeFactors
  let e:=m.factorization
  have base:=JointStageBudget.family_with_stages h hm th simple
  have pos (p:ℕ) (ip:p∈K) : 0<e p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ip)
  have leg:=sum_le_sum (s:=K) (fun p ip=>price (e:=e p)
    (fun d=>off (d.trans (Nat.dvd_of_mem_primeFactors ip))))
  have pc : (pairs m).card=pairMass K (fun _=>1) := by simp [pairMass,K,pairs]
  rw [pc] at base
  change 2^K.card+pairMass K e+(∑p∈K,stages p (e p))≤30+pairMass K (fun _=>1)+K.card at base
  have b : 2^K.card+pairMass K e+(∑p∈K,lower (e p))≤30+pairMass K (fun _=>1)+K.card := by omega
  have total : m.primeFactorsList.length=∑p∈K,e p := factor_sum m
  have old:=PairMultiplicityBounds.all_limits h hm th simple
  refine ⟨?_,?_,?_⟩
  · intro card
    have upper:=old.1
    obtain ⟨p,q,pq,eq⟩:=card_eq_two.mp card
    have hp := pos p (by change p∈m.primeFactors; simp [eq])
    have hq := pos q (by change q∈m.primeFactors; simp [eq])
    change K={p,q} at eq
    rw [eq] at b total
    simp [pair_insert,pair_single,pq] at b total
    have final := table2 ⟨e p,by omega⟩ ⟨e q,by omega⟩ hp hq (by dsimp; nlinarith only [b])
    dsimp only at final
    omega
  · intro card
    have upper:=old.2.1 card
    obtain ⟨p,q,r,pq,pr,qr,eq⟩:=card_eq_three.mp card
    have hp := pos p (by change p∈m.primeFactors; simp [eq])
    have hq := pos q (by change q∈m.primeFactors; simp [eq])
    have hr := pos r (by change r∈m.primeFactors; simp [eq])
    change K={p,q,r} at eq
    rw [eq] at b total
    simp [pair_insert,pair_single,pq,pr,qr] at b total
    have final := table3 ⟨e p,by omega⟩ ⟨e q,by omega⟩ ⟨e r,by omega⟩ hp hq hr (by dsimp; nlinarith only [b])
    dsimp only at final
    omega
  · intro card
    have upper:=old.2.2 card
    obtain ⟨p,q,r,s,pq,pr,ps,qr,qs,rs,eq⟩:=card_eq_four.mp card
    have hp := pos p (by change p∈m.primeFactors; simp [eq])
    have hq := pos q (by change q∈m.primeFactors; simp [eq])
    have hr := pos r (by change r∈m.primeFactors; simp [eq])
    have hs := pos s (by change s∈m.primeFactors; simp [eq])
    change K={p,q,r,s} at eq
    rw [eq] at b total
    simp [pair_insert,pair_single,pq,pr,ps,qr,qs,rs] at b total
    have final := table4 ⟨e p,by omega⟩ ⟨e q,by omega⟩ ⟨e r,by omega⟩ ⟨e s,by omega⟩ hp hq hr hs (by dsimp; nlinarith only [b])
    dsimp only at final
    omega

theorem unitary_limits {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only3 : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=3) (hm : Odd m)
    (ha : padicValNat 2 n=8*m) (he : n.factorization 3=764) :
    (m.primeFactors.card=2 → m.primeFactorsList.length≤17) ∧
      (m.primeFactors.card=3 → m.primeFactorsList.length≤11) ∧
      (m.primeFactors.card=4 → m.primeFactorsList.length≤7) := by
  obtain ⟨W,h,th,simple⟩ := unitary_model hn only3 hm ha (by rw [he])
  rw [he] at th simple
  exact limits h hm th simple

theorem marking_limits {T : (ℕ→ℕ)→ℕ→ℕ→ℕ→ℕ}
    (rules : ∀ g b c, T g b c 2=b ∧ T g b c 3=c ∧
      (∀ x y : ℕ, x≠0 → y≠0 → T g b c (x*y)=T g b c x+T g b c y) ∧
      (∀ p : ℕ, p.Prime → 3<p → T g b c p=g p+T g b c (p+1)))
    {m : ℕ} (hm : Odd m)
    (fits : ∀ (g : ℕ→ℕ) (B c : ℕ), (∀ p,B<p → g p=0) →
      T g 0 c ((256^m+1)*(1+3^764)) ≤ 764*c + ∑ p ∈ Finset.range (B+1), g p) :
    (m.primeFactors.card=2 → m.primeFactorsList.length≤17) ∧
      (m.primeFactors.card=3 → m.primeFactorsList.length≤11) ∧
      (m.primeFactors.card=4 → m.primeFactorsList.length≤7) := by
  obtain ⟨W,h,th,simple⟩ := marking_model rules hm (by decide : 764%8=4) fits
  exact limits h hm th simple

end JointStageLimits
#print axioms JointStageLimits.limits
#print axioms JointStageLimits.unitary_limits
#print axioms JointStageLimits.marking_limits
