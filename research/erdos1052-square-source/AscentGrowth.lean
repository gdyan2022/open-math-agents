import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1
import Mathlib

/-! # Growth of the complete components on a square-witness path

For a unitary perfect number, a square in a shifted component starts a path
at a full odd prime power of size at least p². In the ascent of #90226 each
unique-source link multiplies the starting excess above one by at least 2.
Here every odd divisor g≥3 of a recipient exponent e gives the sharper
factor r^(e/g). The corresponding complete incoming component is at most
r^(e-e/g). The least eligible g supplies the strongest such price.
The exact product of prices applies on the full list of visited recipients.

In particular a terminal r<p must satisfy v_r(n)≥4. If the exponent is
four, the last incoming prime is one modulo eight. More generally, writing
e=m*g, r^j<p and g odd with g≥3 imply m*(g-1)≥2*j+2. For an odd prime
exponent e<p the last incoming prime t satisfies ord_t(-r)=e and 2e∣t-1.

The square-witness formulation is due to @ryansolves in #45416. The
valuation argument uses the standard odd-prime lifting-the-exponent identity
in Mathlib. The component product formulas come from the merged ancestor R2.
The path relation is stated explicitly so this file can be checked against
the merged parent of #90226. -/

/- If a square witness has a certificate ending at a smaller prime,
the terminal prime has exponent at least four. At exponent four, the
preceding prime is one modulo eight. These conclusions apply whether the
terminal was supplied by one shift or several. -/

namespace SquareDescendingRoot
open Finset

def V (n r : ℕ) := r^n.factorization r
def Shared (n r : ℕ) : Prop := ∃ q∈n.primeFactors,∃t∈n.primeFactors,
  q≠t ∧ r∣1+V n q ∧ r∣1+V n t
def Edge (n : ℕ) (x y : ℕ×ℕ) : Prop := y.2=x.2+1 ∧ y.1∈n.primeFactors.erase 2 ∧
  ¬Shared n x.1 ∧ V n x.1∣1+V n y.1 ∧ 2*(V n x.1-1)≤V n y.1-1

/-- No prime power as large as p² can divide the cubic shift of a base r<p. -/
theorem cubic {r p t d : ℕ} (r3 : 3≤r) (rp : r<p) (tp : t.Prime)
    (dvd : t^d∣1+r^3) : t^d<p^2 := by
  obtain ⟨b,rfl⟩ : ∃b,r=b+1 := ⟨r-1,by omega⟩
  let A := b+2
  let B := b^2+b+1
  have split : 1+(b+1)^3=A*B := by dsimp [A,B]; ring
  rw [split] at dvd
  have aPos : 0<A := by dsimp [A]; omega
  have bPos : 0<B := by dsimp [B]; omega
  have cmp := Nat.mul_self_le_mul_self (show b+2≤p by omega)
  have ltA : A<p^2 := by dsimp [A]; nlinarith
  have ltB : B<p^2 := by dsimp [B]; nlinarith
  by_cases da : t∣A
  · by_cases db : t∣B
    · have d3 : t∣3 := by
        have h : t∣A^2+3 := by
          rw [show A^2+3=B+3*A by dsimp [A,B]; ring]
          exact dvd_add db (da.mul_left 3)
        exact (Nat.dvd_add_right (da.trans (dvd_pow_self _ (by decide : 2≠0)))).mp h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq tp Nat.prime_three).mp d3
      obtain ⟨j,hh⟩ : ∃j,b=3*j+1 := by
        dsimp [A] at da; exact ⟨b/3,by omega⟩
      let w := 3*j^2+3*j+1
      have beq : B=3*w := by dsimp [B,w]; rw [hh]; ring
      have nw : ¬3∣w := by dsimp [w]; omega
      have co := (Nat.prime_three.coprime_iff_not_dvd.mpr nw).pow_left d
      rw [beq,←mul_assoc] at dvd
      have small := Nat.le_of_dvd (show 0<A*3 by positivity) (co.dvd_of_dvd_mul_right dvd)
      dsimp [A] at small; nlinarith
    · exact (Nat.le_of_dvd aPos (((tp.coprime_iff_not_dvd.mpr db).pow_left d).dvd_of_dvd_mul_right dvd)).trans_lt ltA
  · exact (Nat.le_of_dvd bPos (((tp.coprime_iff_not_dvd.mpr da).pow_left d).dvd_of_dvd_mul_left dvd)).trans_lt ltB

theorem fourth_period {r t : ℕ} (tp : t.Prime) (odd : t≠2) (d : t∣1+r^4) : 8∣t-1 := by
  let _ : Fact t.Prime := ⟨tp⟩
  have neg : (-1:ZMod t)≠1 := by
    intro e
    have z : (2:ZMod t)=0 := by linear_combination -e
    have dvd := (ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using z)
    exact odd ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp dvd)
  have z := (ZMod.natCast_eq_zero_iff (1+r^4) t).mpr d
  push_cast at z
  have pow : (r:ZMod t)^(2^2)= -1 := by norm_num at ⊢; linear_combination z
  have ord : orderOf (r:ZMod t)=2^(2+1) := orderOf_eq_prime_pow (p:=2) (n:=2)
    (by rw [pow]; exact neg) (by rw [pow_succ,pow_mul,pow]; norm_num)
  have nonzero : (r:ZMod t)≠0 := by
    intro h
    rw [h,zero_pow (by decide)] at pow
    exact one_ne_zero (neg_eq_zero.mp pow.symm)
  simpa [ord] using ZMod.orderOf_dvd_card_sub_one nonzero

private theorem start {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime)
    (odd : p≠2) (mq : q∈n.primeFactors) (sq : p^2∣1+V n q) :
    p∈n.primeFactors.erase 2 ∧ p^2≤V n p := by
  have bal := (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne').symm.trans
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2
  have ds := sq.trans (dvd_prod_of_mem (fun x=>1+x^n.factorization x) mq)
  rw [bal] at ds
  have dn := (((Nat.coprime_primes pp Nat.prime_two).mpr odd).pow_left 2).dvd_of_dvd_mul_left ds
  have pn := (dvd_pow_self p (by decide : 2≠0)).trans dn
  exact ⟨mem_erase.mpr ⟨odd,Nat.mem_primeFactors.mpr ⟨pp,pn,hn.2.ne'⟩⟩,
    Nat.pow_le_pow_right pp.pos ((pp.pow_dvd_iff_le_factorization hn.2.ne').mp dn)⟩

private theorem dominates {n p : ℕ} (pm : p∈n.primeFactors.erase 2) (init : p^2≤V n p)
    {z : ℕ×ℕ} (path : Relation.ReflTransGen (Edge n) (p,0) z) :
    z.1∈n.primeFactors.erase 2 ∧ p^2≤V n z.1 := by
  induction path with
  | refl => exact ⟨pm,init⟩
  | tail pre last ih =>
    obtain ⟨_,hm,_,_,growth⟩ := last
    have xp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase pm)
    have large : 2≤p^2 := xp.two_le.trans (Nat.le_self_pow (by decide : 2≠0) _)
    exact ⟨hm,by have := ih.2; omega⟩

/-- Every descending terminal admits an explicit last prime and yields both
the lower bound on the terminal exponent and the period at exponent four. -/
theorem endpoint {n p q r k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime)
    (odd : p≠2) (mq : q∈n.primeFactors) (sq : p^2∣1+V n q)
    (path : Relation.ReflTransGen (Edge n) (p,0) (r,k)) (lower : r<p) :
    4≤n.factorization r ∧ ∃t∈n.primeFactors.erase 2,∃j,
      Relation.ReflTransGen (Edge n) (p,0) (t,j) ∧ Edge n (t,j) (r,k) ∧
      p^2≤V n t ∧ (n.factorization r=4 → t%8=1) := by
  obtain ⟨pm,init⟩ := start hn pp odd mq sq
  rcases path.cases_tail with e|⟨⟨t,j⟩,pre,last⟩
  · have bad := congrArg Prod.fst e; simp at bad; omega
  have dom := dominates pm init pre
  have tp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase dom.1)
  have rm := last.2.1
  have dvd := last.2.2.2.1
  have rprime := Nat.prime_of_mem_primeFactors (mem_of_mem_erase rm)
  have r3 : 3≤r := by have := ne_of_mem_erase rm; have := rprime.two_le; omega
  have four : 4≤n.factorization r := by
    by_contra! small
    by_cases e : n.factorization r=3
    · have d : V n t∣1+r^3 := by simpa [V,e] using dvd
      exact (Nat.not_lt_of_ge dom.2) (cubic r3 lower tp d)
    · have step := Nat.pow_le_pow_right rprime.pos (by omega : n.factorization r≤2)
      have le := Nat.le_of_dvd (show 0<1+V n r by omega) dvd
      change V n t≤1+r^n.factorization r at le
      have cmp := Nat.mul_self_le_mul_self (show r+1≤p by omega)
      have lo := dom.2
      nlinarith
  refine ⟨four,t,dom.1,j,pre,last,dom.2,?_⟩
  · intro e
    have exp := tp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase dom.1))
    have d : t∣1+r^4 := by simpa only [V,e] using (dvd_pow_self t exp.ne').trans dvd
    have hi := fourth_period tp (ne_of_mem_erase dom.1) d
    have := tp.two_le
    omega

end SquareDescendingRoot

/- A complete odd prime power dividing an odd shift of exponent at least
five fits below the base to one exponent less. This gives an even integer
lower bound for the exponent at any smaller terminal in a square path. -/

namespace SquareDescendingOdd
open Finset SquareDescendingRoot

theorem linear_part {r e t d : ℕ} (tp : t.Prime) (ot : t≠2) (oe : Odd e)
    (factor : t∣r+1) (dvd : t^d∣1+r^e) : t^d∣(r+1)*e := by
  let _ : Fact t.Prime := ⟨tp⟩
  have nt : ¬t∣r := fun dv => tp.not_dvd_one ((Nat.dvd_add_right dv).mp factor)
  have lte := padicValNat.pow_add_pow (x:=r) (y:=1) (tp.odd_of_ne_two ot) factor nt oe
  rw [one_pow] at lte
  have nz : (r+1)*e≠0 := mul_ne_zero (by omega) oe.pos.ne'
  apply (tp.pow_dvd_iff_le_factorization nz).mpr
  have le := (tp.pow_dvd_iff_le_factorization (show 1+r^e≠0 by omega)).mp dvd
  rw [Nat.factorization_def _ tp,Nat.add_comm 1] at le
  rw [Nat.factorization_def _ tp,padicValNat.mul (by omega) oe.pos.ne']
  omega

private theorem base_growth {r e : ℕ} (r3 : 3≤r) (e4 : 4≤e) :
    (r+1)*e≤ r^(e-1) := by
  have grow (j : ℕ) : (r+1)*(j+4)≤r^(j+3) := by
    induction j with
    | zero =>
      have v := Nat.mul_self_le_mul_self r3
      have w := Nat.mul_le_mul_right r v
      simp only [Nat.zero_add]
      nlinarith
    | succ j ih =>
      have factor : j+1+4≤r*(j+4) := by
        nlinarith only [Nat.mul_le_mul_right (j+4) r3]
      calc
        (r+1)*(j.succ+4) ≤ (r+1)*(r*(j+4)) := Nat.mul_le_mul_left _ factor
        _ = ((r+1)*(j+4))*r := by ring
        _ ≤ r^(j+3)*r := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [←pow_succ]
  obtain ⟨j,ej⟩ : ∃j,e=j+4 := ⟨e-4,by omega⟩
  simpa [ej,show j+4-1=j+3 by omega] using grow j

theorem odd_power {r e t d : ℕ} (r3 : 3≤r) (e5 : 5≤e) (oe : Odd e)
    (tp : t.Prime) (ot : t≠2) (dvd : t^d∣1+r^e) : t^d≤r^(e-1) := by
  by_cases f : t∣r+1
  · exact (Nat.le_of_dvd (Nat.mul_pos (by omega) oe.pos) (linear_part tp ot oe f dvd)).trans
      (base_growth r3 (by omega))
  have split := oe.nat_add_dvd_pow_add_pow r 1
  rw [one_pow] at split
  obtain ⟨Q,eq⟩ := split
  rw [Nat.add_comm 1,eq] at dvd
  have div := ((tp.coprime_iff_not_dvd.mpr f).pow_left d).dvd_of_dvd_mul_left dvd
  have qp : 0<Q := by
    by_contra! z
    have hz : Q=0 := by omega
    simp [hz] at eq
  apply (Nat.le_of_dvd qp div).trans
  have pow : r^e=r*r^(e-1) := by
    conv_lhs => rw [show e=e-1+1 by omega,pow_succ,Nat.mul_comm]
  have positive : 0<r^(e-1) := pow_pos (by omega) _
  apply Nat.le_of_mul_le_mul_left _ (show 0<r+1 by omega)
  rw [←eq,pow]
  nlinarith

theorem exponent_floor {n p q r k j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime)
    (op : p≠2) (mq : q∈n.primeFactors) (sq : p^2∣1+V n q)
    (path : Relation.ReflTransGen (Edge n) (p,0) (r,k))
    (jpos : 1≤j) (little : r^j<p) : 2*j+2≤n.factorization r := by
  have small : r<p := (Nat.le_self_pow (show j≠0 by omega) r).trans_lt little
  obtain ⟨four,t,mt,b,_,edge,big,_⟩ := endpoint hn pp op mq sq path small
  have rm := edge.2.1
  have rp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase rm)
  have r3 : 3≤r := by have := ne_of_mem_erase rm; have := rp.two_le; omega
  have tp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase mt)
  have dvd := edge.2.2.2.1
  have less : r^(2*j)<p^2 := by
    rw [Nat.mul_comm 2 j,pow_mul]
    exact Nat.pow_lt_pow_left little (by decide)
  by_contra! bad
  by_cases middle : n.factorization r=2*j+1
  · have oe : Odd (n.factorization r) := ⟨j,by omega⟩
    have hi := odd_power r3 (by omega : 5≤n.factorization r) oe tp (ne_of_mem_erase mt) dvd
    change t^n.factorization t≤r^(n.factorization r-1) at hi
    have eq : n.factorization r-1=2*j := by omega
    rw [eq] at hi
    change p^2≤t^n.factorization t at big
    omega
  · have e := Nat.pow_le_pow_right rp.pos (by omega : n.factorization r≤2*j)
    have hi := Nat.le_of_dvd (show 0<1+V n r by omega) dvd
    change V n t≤1+r^n.factorization r at hi
    have cmp := Nat.mul_self_le_mul_self (show r^j+1≤p by omega)
    have pos : 0<r^j := pow_pos rp.pos _
    rw [Nat.mul_comm 2 j,pow_mul] at e
    nlinarith

theorem prime_period {r p t e d : ℕ} (rp : r<p) (small : e<p) (ep : e.Prime)
    (oe : Odd e) (tp : t.Prime) (nt : t≠2) (pd : 0<d)
    (dvd : t^d∣1+r^e) (heavy : p^2≤t^d) :
    orderOf (-(r:ZMod t))=e ∧ 2*e∣t-1 := by
  let _ : Fact t.Prime := ⟨tp⟩
  let _ : Fact e.Prime := ⟨ep⟩
  have no : ¬t∣r+1 := by
    intro f
    have hi := Nat.le_of_dvd (Nat.mul_pos (by omega) oe.pos) (linear_part tp nt oe f dvd)
    have le := Nat.mul_le_mul_right e (show r+1≤p by omega)
    have strict := Nat.mul_lt_mul_of_pos_left small (show 0<p by omega)
    nlinarith
  have base := (dvd_pow_self t pd.ne').trans dvd
  have z := (ZMod.natCast_eq_zero_iff (1+r^e) t).mpr base
  push_cast at z
  have power : (-(r:ZMod t))^e=1 := by rw [oe.neg_pow]; linear_combination -z
  have diff : -(r:ZMod t)≠1 := by
    intro h
    apply no
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; linear_combination -h)
  have ord := orderOf_eq_prime power diff
  have nz : -(r:ZMod t)≠0 := by intro h; rw [h,zero_pow oe.pos.ne'] at power; exact zero_ne_one power
  have de : e∣t-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nz
  have odd := tp.odd_of_ne_two nt
  have dt : 2∣t-1 := by obtain ⟨a,ha⟩ := odd; exact ⟨a,by omega⟩
  exact ⟨ord,oe.coprime_two_left.mul_dvd_of_dvd_of_dvd dt de⟩

end SquareDescendingOdd

/- Each odd exponent at least three improves the factor 2 on its incoming
edge to the actual prime base. A list records the individual recipients
in reverse chronological order, and its product bounds the whole ascent. -/

namespace SquarePathPrices
open Finset SquareDescendingRoot SquareDescendingOdd

theorem all_odd {r t d e : ℕ} (r3 : 3≤r) (odd : Odd e) (large : 3≤e)
    (tp : t.Prime) (nt : t≠2) (dvd : t^d∣1+r^e) : t^d≤r^(e-1) := by
  by_cases h5 : 5≤e
  · exact odd_power r3 h5 odd tp nt dvd
  obtain ⟨k,hk⟩ := odd
  have eq : e=3 := by omega
  rw [eq] at dvd ⊢
  by_cases f : t∣r+1
  · have r4 : 4≤r := by
      by_contra! small
      have eq : r=3 := by omega
      have dt : t∣2^2 := by simpa [eq] using f
      exact nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp (tp.dvd_of_dvd_pow dt))
    have split := linear_part tp nt (by decide : Odd 3) f dvd
    have le := Nat.le_of_dvd (show 0<(r+1)*3 by omega) split
    have grow := Nat.mul_le_mul_right r r4
    change t^d≤r^2
    nlinarith
  · obtain ⟨b,rfl⟩ : ∃b,r=b+1 := ⟨r-1,by omega⟩
    have eq : 1+(b+1)^3=(b+1+1)*(b^2+b+1) := by ring
    rw [eq] at dvd
    have d := ((tp.coprime_iff_not_dvd.mpr f).pow_left d).dvd_of_dvd_mul_left dvd
    have le := Nat.le_of_dvd (show 0<b^2+b+1 by omega) d
    change _≤(b+1)^2
    nlinarith

def Price (n r : ℕ) := if Odd (n.factorization r) ∧ 3≤n.factorization r then r else 2

theorem priced {n : ℕ} {x y : ℕ×ℕ} (mx : x.1∈n.primeFactors.erase 2)
    (edge : Edge n x y) : Price n y.1*(V n x.1-1)≤V n y.1-1 := by
  rcases edge with ⟨_,my,_,dvd,ordinary⟩
  by_cases high : Odd (n.factorization y.1) ∧ 3≤n.factorization y.1
  · have xp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase mx)
    have yp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase my)
    have big : 3≤y.1 := by have := yp.two_le; have := ne_of_mem_erase my; omega
    have smaller : V n x.1≤y.1^(n.factorization y.1-1) :=
      all_odd big high.1 high.2 xp (ne_of_mem_erase mx) dvd
    have mult := Nat.mul_le_mul_left y.1 smaller
    have eq : y.1*y.1^(n.factorization y.1-1)=V n y.1 := by
      rw [Nat.mul_comm,←pow_succ,V]; congr 1; omega
    rw [eq] at mult
    rw [Price,if_pos high,Nat.mul_sub_left_distrib,Nat.mul_one]
    omega
  · simpa only [Price,if_neg high] using ordinary

/-- Actual recipients in reverse order, with the underlying R4 edge retained
at each extension. -/
inductive Trace (n p : ℕ) : List ℕ→(ℕ×ℕ)→Prop
  | start : Trace n p [] (p,0)
  | step {L x y} : Trace n p L x → Edge n x y → Trace n p (y.1::L) y

theorem path_bound_of {n p : ℕ} (price : ℕ→ℕ)
    (gain : ∀ {x y : ℕ×ℕ}, x.1∈n.primeFactors.erase 2 → Edge n x y →
      2≤price y.1 ∧ price y.1*(V n x.1-1)≤V n y.1-1) (mp : p∈n.primeFactors.erase 2) {z : ℕ×ℕ}
    (path : Relation.ReflTransGen (Edge n) (p,0) z) :
    ∃L : List ℕ, Trace n p L z ∧ L.length=z.2 ∧ z.1∈n.primeFactors.erase 2 ∧
      2^z.2≤(L.map price).prod ∧
      (L.map price).prod*(V n p-1)≤V n z.1-1 := by
  induction path with
  | refl => exact ⟨[],.start,rfl,mp,by simp,by simp⟩
  | @tail x y pre edge ih =>
    obtain ⟨L,trace,len,mx,tw,acc⟩ := ih
    obtain ⟨floor,key⟩ := gain mx edge
    have iy := edge.1
    have my := edge.2.1
    refine ⟨y.1::L,Trace.step trace edge,by simpa [len] using iy.symm,my,?_,?_⟩
    · rw [iy,pow_succ]
      simpa [Nat.mul_comm] using Nat.mul_le_mul tw floor
    · simp only [List.map_cons,List.prod_cons,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left (price y.1) acc).trans key

theorem path_bound {n p : ℕ} (mp : p∈n.primeFactors.erase 2) {z : ℕ×ℕ}
    (path : Relation.ReflTransGen (Edge n) (p,0) z) :
    ∃L : List ℕ, Trace n p L z ∧ L.length=z.2 ∧ z.1∈n.primeFactors.erase 2 ∧
      2^z.2≤(L.map (Price n)).prod ∧
      (L.map (Price n)).prod*(V n p-1)≤V n z.1-1 := by
  apply path_bound_of (Price n) _ mp path
  intro x y mx edge
  refine ⟨?_,priced mx edge⟩
  dsimp [Price]; split
  · exact (Nat.prime_of_mem_primeFactors (mem_of_mem_erase edge.2.1)).two_le
  · rfl

end SquarePathPrices

/- For an odd divisor g≥3 of the exponent e of an actual recipient r, the
whole incoming prime power is at most r^(e-e/g). The least such g gives the
largest resulting factor on the path. -/

namespace SquareDivisorPrices
open Finset SquareDescendingRoot SquarePathPrices

theorem factor_bound {r t d g m : ℕ} (r3 : 3≤r) (mp : 0 < m)
    (odd : Odd g) (big : 3≤g) (tp : t.Prime) (nt : t≠2)
    (dvd : t^d∣1+r^(m*g)) : t^d≤r^(m*(g-1)) := by
  have d' : t^d∣1+(r^m)^g := by simpa only [pow_mul] using dvd
  have large : 3≤r^m := r3.trans (Nat.le_self_pow mp.ne' _)
  simpa only [pow_mul] using all_odd large odd big tp nt d'

def Valid (e g : ℕ) : Prop := 3≤g ∧ Odd g ∧ g∣e
instance (e g : ℕ) : Decidable (Valid e g) := by unfold Valid; infer_instance

noncomputable def Price (n r : ℕ) : ℕ := by
  classical
  exact if h : ∃g,Valid (n.factorization r) g then r^(n.factorization r/Nat.find h) else 2

theorem best {n r g : ℕ} (rm : r∈n.primeFactors.erase 2) (h : Valid (n.factorization r) g) :
    r^(n.factorization r/g)≤Price n r := by
  classical
  have ex : ∃g,Valid (n.factorization r) g := ⟨g,h⟩
  rw [Price,dif_pos ex]
  apply Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (mem_of_mem_erase rm)).pos
  apply Nat.div_le_div_left (Nat.find_min' ex h)
  have lo := (Nat.find_spec ex).1
  omega

theorem edge_growth {n : ℕ} {x y : ℕ×ℕ} (mx : x.1∈n.primeFactors.erase 2)
    (edge : Edge n x y) : 2≤Price n y.1 ∧
    Price n y.1*(V n x.1-1)≤V n y.1-1 := by
  classical
  obtain ⟨_,my,_,dvd,base⟩ := edge
  have yp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase my)
  have y3 : 3≤y.1 := by have := yp.two_le; have := ne_of_mem_erase my; omega
  by_cases ex : ∃g,Valid (n.factorization y.1) g
  · rw [Price,dif_pos ex]
    let g := Nat.find ex
    let m := n.factorization y.1/g
    obtain ⟨g3,odd,div⟩ : Valid (n.factorization y.1) g := Nat.find_spec ex
    have eq : m*g=n.factorization y.1 := Nat.div_mul_cancel div
    have pexp := yp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp (mem_of_mem_erase my)).2.2
      (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase my))
    have mp : 0 < m := Nat.pos_of_ne_zero (fun h =>
      pexp.ne' (eq.symm.trans (by rw [h,zero_mul])))
    change 2≤y.1^m ∧ y.1^m*(V n x.1-1)≤V n y.1-1
    have xp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase mx)
    have d : V n x.1∣1+y.1^(m*g) := by simpa only [eq,V] using dvd
    have lo : V n x.1≤y.1^(m*(g-1)) :=
      factor_bound y3 mp odd g3 xp (ne_of_mem_erase mx) d
    have v := Nat.mul_le_mul_left (y.1^m) lo
    have exp : m+m*(g-1)=m*g := by
      calc
        _ = m*((g-1)+1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel (show 1≤g by omega)]
    rw [←pow_add,exp,eq] at v
    change y.1^m*V n x.1≤V n y.1 at v
    have price2 : 2≤y.1^m := yp.two_le.trans (Nat.le_self_pow mp.ne' _)
    refine ⟨price2,?_⟩
    rw [Nat.mul_sub_left_distrib,Nat.mul_one]; omega
  · simpa [Price,ex] using base

theorem path_bound {n p : ℕ} (mp : p∈n.primeFactors.erase 2) {z : ℕ×ℕ}
    (path : Relation.ReflTransGen (Edge n) (p,0) z) :
    ∃L : List ℕ, Trace n p L z ∧ L.length=z.2 ∧ z.1∈n.primeFactors.erase 2 ∧
      2^z.2≤(L.map (Price n)).prod ∧
      (L.map (Price n)).prod*(V n p-1)≤V n z.1-1 := by
  exact SquarePathPrices.path_bound_of (Price n) edge_growth mp path

theorem endpoint {n p q r k j g m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (op : p≠2) (mq : q∈n.primeFactors) (sq : p^2∣1+V n q)
    (path : Relation.ReflTransGen (Edge n) (p,0) (r,k))
    (jpos : 1≤j) (little : r^j<p) (odd : Odd g) (g3 : 3≤g)
    (eq : m*g=n.factorization r) : 2*j+2 ≤ m*(g-1) := by
  have small := (Nat.le_self_pow (show j≠0 by omega) r).trans_lt little
  obtain ⟨four,t,mt,b,_,edge,heavy,_⟩ := SquareDescendingRoot.endpoint hn pp op mq sq path small
  have mp : 0 < m := by
    by_contra! z
    have h : m=0 := by omega
    simp [h] at eq
    omega
  have tp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase mt)
  have rm := edge.2.1
  have rp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase rm)
  have r3 : 3≤r := by have := rp.two_le; have := ne_of_mem_erase rm; omega
  have dvd := edge.2.2.2.1
  have dv : V n t∣1+r^(m*g) := by simpa only [V,eq] using dvd
  have bound : V n t≤r^(m*(g-1)) := factor_bound r3 mp odd g3 tp (ne_of_mem_erase mt) dv
  have lt : r^(2*j)<p^2 := by rw [Nat.mul_comm 2 j,pow_mul]; exact Nat.pow_lt_pow_left little (by decide)
  have bigger : 2*j < m*(g-1) := by
    by_contra! low
    have v : r^(m*(g-1))≤r^(2*j) := Nat.pow_le_pow_right rp.pos low
    omega
  obtain ⟨a,ha⟩ := odd
  have par : m*(g-1)=2*(m*a) := by rw [ha]; simp; ring
  omega

end SquareDivisorPrices

#print axioms SquareDescendingRoot.endpoint
#print axioms SquareDescendingOdd.prime_period
#print axioms SquareDivisorPrices.path_bound
#print axioms SquareDivisorPrices.endpoint
