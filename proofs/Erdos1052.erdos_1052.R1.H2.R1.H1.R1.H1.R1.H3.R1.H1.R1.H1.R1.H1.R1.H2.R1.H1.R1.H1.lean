import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

import Mathlib


/-! The geometric-quotient classification and exact-order divisor paths.
The frontier sum, source partition, and dyadic-cycle estimates are replayed
from @drdedge (f760c64526). The binary normalization builds on @VestigeClub.
Graham's prime paths and the parent sieve from @cole-dexter are used below. -/

namespace ThreePrimeLayerProof

namespace SevenFrontier
open Finset

theorem sum_excess_product (L : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ q ∈ L, 1 ≤ w q) :
    (1 - ∑q ∈ L, (w q - 1)) * (∏q ∈ L,w q) ≤ 1 := by
  classical
  induction L using Finset.induction_on with
  | empty => simp
  | @insert q L hq ih =>
    have hq1 := hw q (Finset.mem_insert_self q L)
    have hL (j) (hj : j∈L) := hw j (Finset.mem_insert_of_mem hj)
    have hS : 0 ≤ ∑j∈L,(w j-1) := Finset.sum_nonneg (fun j hj => sub_nonneg.mpr (hL j hj))
    have hP : 0 ≤ ∏j∈L,w j := Finset.prod_nonneg (fun j hj => le_trans zero_le_one (hL j hj))
    have hD := mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1)
       (add_nonneg (sub_nonneg.mpr hq1) hS)) hP
    rw [Finset.sum_insert hq, Finset.prod_insert hq]
    nlinarith only [ih hL,hD]

theorem gap_of_prod {L : Finset ℕ} {w : ℕ → ℚ} {x : ℚ}
    (hw : ∀ q ∈ L, 1 ≤ w q) (hx : 0 ≤ x)
    (h : 1 ≤ x*(∏q∈L,w q)) : 1-x ≤ ∑q∈L,(w q-1) := by
  let S : ℚ := ∑q∈L,(w q-1)
  let Z : ℚ := ∏q∈L,w q
  change 1-x ≤ S
  by_cases big : 1 ≤ S
  · linarith
  have hs : 0≤1-S := by linarith
  have hz : (1-S)*Z≤1 := sum_excess_product L w hw
  have z : 1-S ≤ x := calc
    1-S = (1-S)*1 := (mul_one _).symm
    _ ≤ (1-S)*(x*Z) := mul_le_mul_of_nonneg_left h hs
    _ = x*((1-S)*Z) := by ring
    _ ≤ x*1 := mul_le_mul_of_nonneg_left hz hx
    _ = x := mul_one _
  linarith

end SevenFrontier

namespace SevenFrontier
open Finset

set_option maxHeartbeats 1200000 in
private theorem sum_fourfold (f : ℕ → ℚ) : ∀ (n : ℕ) (T : Finset ℕ) (x : ℚ),
    T.card=n → 0<x → (∀q∈T,x≤f q) →
    (∀q∈T,∀r∈T,q<r → 4*f q≤f r) →
    (∑q∈T, 2/f q) ≤ 8/(3*x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T x card hx _ _
    rw [Finset.card_eq_zero.mp card, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro T x card hx lo step
    have ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q,hq,small⟩ : ∃q∈T,∀r∈T,q≤r :=
      ⟨T.min' ne, Finset.min'_mem T ne, fun r hr => Finset.min'_le T r hr⟩
    have fq : 0<f q := hx.trans_le (lo q hq)
    have rest := ih (T.erase q) (4*f q)
      (by rw [Finset.card_erase_of_mem hq, card]; rfl) (by positivity)
      (fun r hr => step q hq r (Finset.mem_of_mem_erase hr)
        (lt_of_le_of_ne (small r (Finset.mem_of_mem_erase hr))
          (Finset.ne_of_mem_erase hr).symm))
      (fun y hy z hz => step y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz))
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2/f q + (∑r∈T.erase q,2/f r) ≤ 2/f q+8/(3*(4*f q)) := add_le_add_right rest _
      _ = 8/(3*f q) := by field_simp [ne_of_gt fq] <;> ring
      _ ≤ 8/(3*x) := by
        rw [div_le_div_iff₀ (by positivity : 0<3*f q) (by positivity : 0<3*x)]
        linarith [lo q hq]

theorem mersenne_excess_sum {M : Finset ℕ} {e : ℕ} (he : 2≤e)
    (hm : ∀ p∈M, ∃ k:ℕ, e≤k ∧ k%2=1 ∧ p+1=2^k) :
    (∑p∈M, 2/((p:ℚ)-1)) ≤ 8/(3*((2:ℚ)^e-2)) := by
  have cap : 4≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) he
  have cap' : (4:ℚ)≤(2:ℚ)^e := by exact_mod_cast cap
  refine sum_fourfold (fun p:ℕ => (p:ℚ)-1) M.card M ((2:ℚ)^e-2) rfl (by linarith) ?_ ?_
  · intro p hp
    obtain ⟨k,hk,_,eq⟩ := hm p hp
    have h : (2:ℕ)^e≤p+1 := by rw [eq]; exact Nat.pow_le_pow_right (by decide : 0<2) hk
    have h' : (2:ℚ)^e≤(p:ℚ)+1 := by exact_mod_cast h
    linarith
  · intro p hp r hr pr
    obtain ⟨k,_,hk,eq⟩ := hm p hp
    obtain ⟨j,_,hj,er⟩ := hm r hr
    have lt : k<j := by
      by_contra! kj
      have zz := Nat.pow_le_pow_right (by decide : 0<2) kj
      omega
    have kj : k+2≤j := by omega
    have jump : (4:ℕ)*(p+1)≤r+1 := calc
      4*(p+1) = (2:ℕ)^(k+2) := by rw [eq,pow_add]; ring
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) kj
      _ = r+1 := er.symm
    have z : (4:ℚ)*((p:ℚ)+1)≤(r:ℚ)+1 := by exact_mod_cast jump
    linarith

end SevenFrontier

namespace SevenComponents
open Finset

theorem partition_source (P : Finset ℕ) (F G M : ℕ)
    (pr : ∀p∈P,p.Prime ∧ 3<p)
    (eq : F*G*(∏p∈P,(p+1))=M*(∏p∈P,p)) :
    ∃ L R : Finset ℕ, Disjoint L R ∧ L∪R=P ∧ ∃ C D : ℕ, C*D=M ∧
      F*(∏p∈L,(p+1))=C*(∏p∈L,p) ∧ G*(∏p∈R,(p+1))=D*(∏p∈R,p) := by
  classical
  induction P using Finset.strongInduction generalizing F G with
  | H P ih =>
    by_cases ne : P.Nonempty
    · let p := P.max' ne
      have pm : p∈P := P.max'_mem _
      have prime := (pr p pm).1
      have positive := prime.pos
      have last (q) (hq:q∈P) := P.le_max' q hq
      have ndiv (q) (hq:q∈P) : ¬p∣q+1 := by
        intro d
        have le := Nat.le_of_dvd (Nat.succ_pos q) d
        have lq := last q hq
        by_cases same : p=q
        · subst q
          have un := (Nat.dvd_add_right (dvd_refl p)).mp d
          exact prime.not_dvd_one un
        · have qp : q+1=p := by omega
          have po := prime.odd_of_ne_two (by have := (pr p pm).2; omega)
          have qo := (pr q hq).1.odd_of_ne_two (by have := (pr q hq).2; omega)
          obtain ⟨_,py⟩ := po
          obtain ⟨_,qy⟩ := qo
          omega
      have rhs : p∣M*(∏q∈P,q) := (dvd_prod_of_mem (fun q : ℕ=>q) pm).trans (dvd_mul_left _ _)
      rw [←eq] at rhs
      have fg : p∣F ∨ p∣G := by
        rcases prime.dvd_mul.mp rhs with h|h
        · exact prime.dvd_mul.mp h
        · obtain ⟨q,hq,d⟩ := (prime.prime.dvd_finsetProd_iff _).mp h
          exact (ndiv q hq d).elim
      let T := P.erase p
      have smaller : T ⊂ P := erase_ssubset pm
      have sub (q) (hq:q∈T) := pr q (mem_of_mem_erase hq)
      rw [←mul_prod_erase P (fun q:ℕ=>q+1) pm,←mul_prod_erase P (fun q:ℕ=>q) pm] at eq
      rcases fg with ⟨f,hf⟩|⟨g,hg⟩
      · have next : (f*(p+1))*G*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hf] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller (f*(p+1)) G sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨insert p L,R,Finset.disjoint_insert_left.mpr ⟨r,dis⟩,?_,C,D,cd,?_,right⟩
        · rw [insert_union,un,insert_erase pm]
        · rw [prod_insert l,prod_insert l,hf]
          linear_combination p*left
      · have next : F*(g*(p+1))*(∏q∈T,(q+1))=M*(∏q∈T,q) := by
          apply Nat.eq_of_mul_eq_mul_left positive
          dsimp [T]
          rw [hg] at eq
          linear_combination eq
        obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := ih T smaller F (g*(p+1)) sub next
        have outside : p∉L∪R := by rw [un]; exact notMem_erase _ _
        have l : p∉L := fun h=>outside (mem_union_left _ h)
        have r : p∉R := fun h=>outside (mem_union_right _ h)
        refine ⟨L,insert p R,Finset.disjoint_insert_right.mpr ⟨l,dis⟩,?_,C,D,cd,left,?_⟩
        · rw [union_insert,un,insert_erase pm]
        · rw [prod_insert r,prod_insert r,hg]
          linear_combination p*right
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      subst P
      exact ⟨∅,∅,by simp,by simp,F,G,by simpa using eq,by simp,by simp⟩

end SevenComponents

namespace SevenComponents
open Finset
theorem source_le {F C : ℕ} {P : Finset ℕ} (pr : ∀p∈P,0<p)
    (eq : F*(∏q∈P,(q+1))=C*(∏q∈P,q)) : F≤C := by
  have inc : (∏q∈P,q)≤∏q∈P,(q+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left F inc).trans_eq eq) (prod_pos pr)
end SevenComponents

namespace SevenComponents

theorem dyadic_cycle (r : ℕ) : 2^(r+1)%30=
    (if r%4=0 then 2 else if r%4=1 then 4 else if r%4=2 then 8 else 16) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ,Nat.mul_mod,ih]
    have hr:=Nat.mod_lt r (by decide:0<4)
    rcases (by omega : r%4=0 ∨ r%4=1 ∨ r%4=2 ∨ r%4=3) with h|h|h|h <;>
      simp [h,Nat.add_mod]

theorem first_parent_mod {r T : ℕ} (rpos : 0<r) (large : 100≤T) (dy : T=2^r)
    (prime : (T+1).Prime) : (2:ZMod 11)^(T+2)=3 := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt rpos)
  have e:=dyadic_cycle s
  rw [←dy] at e
  have h3 : T%3≠2 := by
    intro h
    have d : 3∣T+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have f:3=T+1 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp d
    omega
  have h5 : T%5≠4 := by
    intro h
    have d : 5∣T+1 := Nat.dvd_of_mod_eq_zero (by omega)
    have f:5=T+1 := (Nat.prime_dvd_prime_iff_eq (by decide) prime).mp d
    omega
  have h30 : T%30=16 := by
    have x := Nat.mod_mod_of_dvd T (by decide : 3∣30)
    have y := Nat.mod_mod_of_dvd T (by decide : 5∣30)
    split at e <;> first | (rw [e] at x; norm_num at x; omega) | skip
    split at e <;> first | (rw [e] at y; norm_num at y; omega) | skip
    split at e <;> first | (rw [e] at x; norm_num at x; omega) | assumption
  have h10 := Nat.mod_mod_of_dvd T (by decide : 10∣30)
  rw [h30] at h10
  have exponent : T+2=10*(T/10)+8 := by omega
  rw [exponent,pow_add,pow_mul,show (2:ZMod 11)^10=1 by decide,one_pow,one_mul]
  decide

end SevenComponents

/- Adapted from @drdedge's SevenComponents.no_dyadic_zero (f760c64526),
which excluded a pure component when the base exponent was a large power of
two. Here every even base exponent at least seven is allowed. The two
specific ordinary primes are forced members of the component. The case of
base exponent one is handled by separating the whole chain ending at seven.
The descendant forest estimate is Graham's, used in the imported reduction. -/

namespace LargeThreeLayer
open Finset SevenFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- The frontier estimate of @drdedge already works from base exponent three. -/
theorem no_composite_small {T G Y : ℕ} {P : Finset ℕ}
    (large : 3≤T) (composite : ¬(T+1).Prime)
    (big : 2^T≤Y) (factor : (2^T+1)*G=2^T*Y+1)
    (pr : ∀q∈P,q.Prime ∧ 3<q) (power : ∃v : ℕ, Y=2^v)
    (balance : G*(∏q∈P,(q+1))=Y*(∏q∈P,q)) : False := by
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
    have ne : k≠T+1 := fun e=>composite (e ▸ pk)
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


theorem consecutive_nodes {T G Y : ℕ} {P : Finset ℕ} (evenT : Even T) (sizeCase : 7≤T ∨ (T=4 ∧ 1024≤Y))
    (big : 2^T≤Y) (factor : (2^T+1)*G=2^T*Y+1)
    (pr : ∀q∈P,q.Prime ∧ 3<q) (power : ∃v : ℕ, Y=2^v)
    (balance : G*(∏q∈P,(q+1))=Y*(∏q∈P,q)) :
    2^(T+1)-1 ∈ P ∧ 2^(T+2)-3 ∈ P := by
  by_contra absent
  have T4 : 4≤T := by rcases sizeCase with h|⟨h,_⟩ <;> omega
  let Z : ℕ := 2^T
  change (Z+1)*G=Z*Y+1 at factor
  change Z≤Y at big
  have z4 : 4≤Z := (by decide : 4≤2^4).trans (Nat.pow_le_pow_right (by decide) T4)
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
  let Q : ℕ := 2*Z-1
  have Qeq : Q+1=2*Z := by dsimp [Q]; omega
  have q4 : 4≤Q := by omega
  have mod3 (p) (hp:p∈P) : p%3=1 := by
    have no3 (t) (ht:t∈P) : ¬3∣t := fun dv=>by
      have e:3=t := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr t ht).1).mp dv
      have g:3<t := (pr t ht).2
      omega
    have neg : ¬3∣p+1 := by
      intro dv
      have divides := dv.trans ((dvd_prod_of_mem (fun v:ℕ=>v+1) hp).trans (dvd_mul_left _ G))
      rw [balance] at divides
      rcases Nat.prime_three.dvd_mul.mp divides with d|d
      · exact (by decide : 3∉({2}:Finset ℕ)) (only2 _ Nat.prime_three d)
      · obtain ⟨q,hq,dq⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp d
        exact no3 q hq dq
    have := no3 p hp
    omega
  have parents (p : ℕ) (pP:p∈P) (qP:Q∈P) (d:Q∣p+1) : 8*Q-1≤p := by
    obtain ⟨k,eq⟩:=d
    have p3:=mod3 p pP
    have q3:=mod3 Q qP
    have pOdd := (pr p pP).1.mod_two_eq_one_iff_ne_two.mpr (pp p pP).2
    have qOdd := (pr Q qP).1.mod_two_eq_one_iff_ne_two.mpr (pp Q qP).2
    have pa := congrArg (·%2) eq
    have pb := congrArg (·%3) eq
    simp only [Nat.add_mod,Nat.mul_mod,pOdd,qOdd,Nat.mod_mod,one_mul] at pa
    simp only [Nat.add_mod,Nat.mul_mod,p3,q3,Nat.mod_mod,one_mul] at pb
    by_cases big8 : 8≤k
    · have le : 8*Q≤p+1 := by simpa only [mul_comm 8 Q,eq] using Nat.mul_le_mul_left Q big8
      omega
    have k2 : k=2 := by omega
    rw [k2] at eq
    have peq : p+3=2^(T+2) := by rw [pow_add]; change p+3=Z*4; omega
    exact False.elim (absent ⟨by simpa [Q, Z, pow_succ, Nat.mul_comm] using qP,
      by rwa [show 2^(T+2)-3=p by omega]⟩)
  let B : ℕ→ℚ := fun p=> if p=Q then 1+5/(4*(Q:ℚ)-1) else W p
  have qbound : (4:ℚ)≤Q := by exact_mod_cast q4
  have qbpos : (0:ℚ)<Q := by linarith
  have denomQ : 0<4*(Q:ℚ)-1 := by linarith
  have bEq : 1+5/(4*(Q:ℚ)-1)=(4*(Q:ℚ)+4)/(4*(Q:ℚ)-1) := by
    rw [show 4*(Q:ℚ)+4=(4*(Q:ℚ)-1)+5 by ring,add_div,div_self (ne_of_gt denomQ)]
  have bin (p) (hp:p∈P) : 1+1/(p:ℚ)≤B p ∧ B p≤W p := by
    by_cases same:p=Q
    · subst p
      simp only [B,if_true]
      dsimp [W]
      constructor
      · apply add_le_add_right
        rw [div_le_div_iff₀ qbpos denomQ]; linarith
      · rw [bEq,div_le_div_iff₀ denomQ (by linarith)]; nlinarith
    · simpa [B,same,W] using (And.intro (one_add_le_B (pr p hp).1.two_le) (le_refl (W p)))
  obtain ⟨L,sub,leaf,low⟩:=master_gen (m:=0) pp only2 yp twice B bin (by
    intro p hp c hc dv _ small
    have same:c=Q := by by_contra different; exact small (by simp [B,W,different])
    subst c
    have pbound : 8*(Q:ℚ)-1≤(p:ℚ) := by
      have m:=parents p hp hc dv
      have a : 8*Q≤p+1 := by omega
      have ar : 8*(Q:ℚ)≤p+1 := by exact_mod_cast a
      linarith
    have use := (bin p hp).2
    have inc : 0≤1+1/(Q:ℚ) := by positivity
    apply (mul_le_mul_of_nonneg_left use inc).trans
    simp only [B,if_true]
    dsimp [W]
    rw [show 1+1/(Q:ℚ)=((Q:ℚ)+1)/Q by rw [add_div,div_self (ne_of_gt qbpos)]]
    rw [bEq]
    rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
    nlinarith only [mul_nonneg (by linarith : 0≤(Q:ℚ)+1) (sub_nonneg.mpr pbound)])
  have allM (q) (hq:q∈L.erase Q) : ∃k:ℕ,T+3≤k ∧ k%2=1 ∧ q+1=2^k := by
    have qo:=ne_of_mem_erase hq
    have hq:=mem_of_mem_erase hq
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
      intro ex
      rw [ex,pow_succ] at eq
      change q+1=Z*2 at eq
      exact qo (by omega)
    have ev : T%2=0 := Nat.mod_eq_zero_of_dvd evenT.two_dvd
    exact ⟨k,by omega,kodd,eq⟩
  have tail := mersenne_excess_sum (by omega : 2≤T+3) allM
  have wt (q) (hq:q∈L) : 1≤B q := by
    apply le_trans _ (bin q (sub hq)).1
    linarith [show (0:ℚ)≤1/q by positivity]
  have rhs : 1≤((G:ℚ)/Y)*(∏q∈L,B q) := by norm_num at low; linarith only [low]
  have gap:=gap_of_prod wt (show (0:ℚ)≤(G:ℚ)/Y by positivity) rhs
  have sumE : (∑q∈L.erase Q,(B q-1))=∑q∈L.erase Q,2/((q:ℚ)-1) := by
    apply sum_congr rfl; intro q hq
    have gt : (3:ℚ)<q := by exact_mod_cast (pr q (sub (mem_of_mem_erase hq))).2
    simp only [B,if_neg (ne_of_mem_erase hq),W]
    field_simp [show (q:ℚ)-1≠0 by linarith]; ring
  have sumB : (∑q∈L,(B q-1)) ≤ 5/(4*(Q:ℚ)-1)+∑q∈L.erase Q,2/((q:ℚ)-1) := by
    by_cases h:Q∈L
    · calc _ = (B Q-1)+(∑q∈L.erase Q,(B q-1)) := (add_sum_erase _ _ h).symm
           _ ≤ _ := by rw [sumE]; simp [B]
    · rw [erase_eq_of_notMem h] at sumE ⊢
      rw [sumE]; linarith [div_nonneg (by norm_num : (0:ℚ)≤5) denomQ.le]
  have zp : (0:ℚ)<Z := by exact_mod_cast (show 0<Z by omega)
  have lower : (4:ℚ)≤Z := by exact_mod_cast z4
  have yy : (0:ℚ)<Y := by exact_mod_cast yp
  have yz : (Z:ℚ)≤Y := by exact_mod_cast big
  have eqQ : ((Z:ℚ)+1)*G=Z*Y+1 := by exact_mod_cast factor
  have identity : 1-(G:ℚ)/Y=(Y-1)/(((Z:ℚ)+1)*Y) := by
    field_simp [ne_of_gt yy,show (Z:ℚ)+1≠0 by linarith]; nlinarith only [eqQ]
  rcases sizeCase with large | ⟨rfl,y1024⟩
  swap
  · have Q31 : Q=31 := rfl
    have far (p : ℕ) (hp:p∈(L.erase Q).erase 127) :
        ∃k:ℕ,11≤k ∧ k%2=1 ∧ p+1=2^k := by
      have ne := ne_of_mem_erase hp
      obtain ⟨k,lowk,odd,eq⟩ := allM p (mem_of_mem_erase hp)
      have prime := (pr p (sub (mem_of_mem_erase (mem_of_mem_erase hp)))).1
      have pk := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
        (by omega) (by convert prime using 1; omega)).2
      have n7 : k≠7 := by rintro rfl; norm_num at eq; omega
      have n9 : k≠9 := by rintro rfl; exact (by decide : ¬Nat.Prime 9) pk
      exact ⟨k,by omega,odd,eq⟩
    have thin := mersenne_excess_sum (by decide : 2≤11) far
    have cutoff : (∑p∈L.erase Q,2/((p:ℚ)-1)) ≤
        2/(127-1:ℚ) + ∑p∈(L.erase Q).erase 127,2/((p:ℚ)-1) := by
      by_cases seen : 127∈L.erase Q
      · exact ((add_sum_erase (L.erase Q) (fun p:ℕ => 2/((p:ℚ)-1)) seen).symm).le
      · rw [erase_eq_of_notMem seen]
        linarith [show (0:ℚ)≤2/(127-1:ℚ) by norm_num]
    have strong : (1:ℚ)/17-1/(17*1024)≤1-(G:ℚ)/Y := by
      rw [identity]
      change (1:ℚ)/17-1/(17*1024)≤((Y:ℚ)-1)/((16+1)*Y)
      rw [le_div_iff₀ (by positivity)]
      have yy' : (1024:ℚ)≤Y := by exact_mod_cast y1024
      linarith
    rw [Q31] at sumB
    rw [Q31] at cutoff thin
    norm_num at sumB cutoff thin strong gap
    linarith only [sumB,cutoff,thin,strong,gap]
  have z100 : (100:ℚ)≤Z := by exact_mod_cast ((by decide : 100≤(2:ℕ)^7).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have strong : 49/(50*(Z:ℚ))<1-(G:ℚ)/Y := by
    rw [identity,div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr yz) (show 0≤(Z:ℚ)-49 by linarith),
      mul_nonneg (sub_nonneg.mpr z100) (le_of_lt zp),zp]
  have qp : (Q:ℚ)+1=2*Z := by exact_mod_cast Qeq
  have p1 : (5:ℚ)/(4*(Q:ℚ)-1)≤16/(25*(Z:ℚ)) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
  have p2 : (8:ℚ)/(3*(8*(Z:ℚ)-2))≤17/(50*(Z:ℚ)) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
  have zpwr : (2:ℚ)^(T+3)=8*(Z:ℚ) := by dsimp [Z]; push_cast; rw [pow_add]; ring
  rw [zpwr] at tail
  have cap : (16:ℚ)/(25*(Z:ℚ))+17/(50*(Z:ℚ))=49/(50*(Z:ℚ)) := by field_simp; ring
  linarith only [p1,p2,tail,sumB,gap,cap,strong]

/-- The base-exponent-one quotient cannot have a pure dyadic balance.
Taking Y=2^(q-1) covers the layer (2^q+1)/3 for every prime q≥7. -/
theorem no_charge_base_one {G Y : ℕ} {P : Finset ℕ} (large : 64≤Y)
    (factor : 3*G=2*Y+1) (pr : ∀p∈P,p.Prime ∧ 3<p)
    (power : ∃v : ℕ, Y=2^v)
    (balance : G*(∏p∈P,(p+1))=Y*(∏p∈P,p)) : False := by
  classical
  let W (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  have yp : 0<Y := by omega
  have pp (p) (hp:p∈P) : p.Prime ∧ p≠2 := ⟨(pr p hp).1,by have := (pr p hp).2; omega⟩
  have only2 (p : ℕ) (hp:p.Prime) (dv:p∣Y) : p∈({2}: Finset ℕ) := by
    obtain ⟨v,hv⟩ := power
    rw [hv] at dv
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow dv))
  have twice : (2^0+1)*G*(∏p∈P,(p+1))=2^(0+1)*Y*(∏p∈P,p) := by
    simpa [mul_assoc] using congrArg (fun t : ℕ => 2*t) balance
  obtain ⟨L,sub,leaf,low⟩ := master_gen (m:=0) pp only2 yp twice W
    (fun p hp => ⟨one_add_le_B (pr p hp).1.two_le,le_rfl⟩)
    (fun _ _ _ _ _ _ hn => False.elim (hn rfl))
  have terminal (p) (hp:p∈L.erase 7) : ∃k:ℕ, 5≤k ∧ k%2=1 ∧ p+1=2^k := by
    have p7 := ne_of_mem_erase hp
    have inL := mem_of_mem_erase hp
    have prime := (pr p (sub inL)).1
    have p3 := (pr p (sub inL)).2
    have only (q : ℕ) (hq : q.Prime) (dv : q∣p+1) : q=2 := by
      by_contra neq
      exact neq (mem_singleton.mp (leaf p inL q hq neq dv))
    let k := (p+1).primeFactorsList.length
    have eq : p+1=2^k := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p)
      (fun hq dv => only _ hq dv)
    have pk := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by intro e; rw [e] at eq; norm_num at eq; omega) (by convert prime using 1; omega)).2
    have odd := pk.mod_two_eq_one_iff_ne_two.mpr (by rintro eq2; rw [eq2] at eq; norm_num at eq; omega)
    have lower : 5≤k := by
      have n1 : k≠1 := by intro h; rw [h] at eq; norm_num at eq; omega
      have n3 : k≠3 := by intro h; rw [h] at eq; norm_num at eq; omega
      omega
    exact ⟨k,lower,odd,eq⟩
  have tail := SevenFrontier.mersenne_excess_sum (by decide : 2≤5) terminal
  norm_num at tail
  have ge (p) (hp:p∈L) : 1≤W p := by
    have bound := one_add_le_B (pr p (sub hp)).1.two_le
    have pos : (0:ℚ)≤1/p := by positivity
    dsimp only [W]
    linarith
  have ppos : 0≤∏p∈L.erase 7,W p := prod_nonneg (fun _ hp =>
    zero_le_one.trans (ge _ (mem_of_mem_erase hp)))
  have cap : (∏p∈L,W p) ≤ (4/3:ℚ)*∏p∈L.erase 7,W p := by
    by_cases h : 7∈L
    · rw [←mul_prod_erase L W h]
      norm_num [W]
    · rw [erase_eq_of_notMem h] at ppos ⊢
      linarith
  have ratio0 : (0:ℚ)≤(G:ℚ)/Y := by positivity
  have hlow : 1≤((G:ℚ)/Y)*(∏p∈L,W p) := by norm_num at low; linarith only [low]
  have tot : 1≤((4/3:ℚ)*((G:ℚ)/Y))*(∏p∈L.erase 7,W p) := by
    calc
      _ ≤ _ := hlow
      _ ≤ _ := mul_le_mul_of_nonneg_left cap ratio0
      _ = _ := by ring
  have gap := SevenFrontier.gap_of_prod (fun p hp => ge p (mem_of_mem_erase hp))
    (mul_nonneg (by norm_num : (0:ℚ)≤4/3) ratio0) tot
  have equal : (∑p∈L.erase 7,(W p-1))=∑p∈L.erase 7,2/((p:ℚ)-1) := by
    apply sum_congr rfl
    intro p hp
    have gt : (3:ℚ)<p := by exact_mod_cast (pr p (sub (mem_of_mem_erase hp))).2
    dsimp only [W]
    field_simp [show (p:ℚ)-1≠0 by linarith]
    ring
  rw [equal] at gap
  have y : (64:ℚ)≤Y := by exact_mod_cast large
  have geom : 3*(G:ℚ)=2*Y+1 := by exact_mod_cast factor
  have fraction : (G:ℚ)/Y≤43/64 := by
    apply (div_le_iff₀ (by positivity : (0:ℚ)<Y)).mpr
    linarith
  linarith only [gap,tail,fraction]

end LargeThreeLayer

/- The component partition is due to @drdedge. The normalization of its
power of two is @VestigeClub's dyadic_exponent. We apply the partition
to arbitrary ternary exponents congruent to two modulo four, keeping the
forced donor 5 in the complementary component. -/

namespace LargeThreeActual
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
  (kernel_balance_three)

def quotient (x m : ℕ) := (x^m+1)/(x+1)

private theorem qeq (x : ℕ) {m : ℕ} (od : Odd m) : (x+1)*quotient x m=x^m+1 := by
  apply Nat.mul_div_cancel'
  simpa only [one_pow] using od.nat_add_dvd_pow_add_pow x 1

private theorem positive (x : ℕ) {m : ℕ} (od : Odd m) : quotient x m≠0 := by
  intro bad
  have eq := qeq x od
  rw [bad,mul_zero] at eq
  omega

private theorem geom (x : ℕ) {m : ℕ} (od : Odd m) :
    (quotient x m : ℤ) = ∑ i ∈ range m, (-(x:ℤ))^i := by
  have eq : ((x:ℤ)+1)*(quotient x m:ℤ)=(x:ℤ)^m+1 := by exact_mod_cast qeq x od
  have s := mul_geom_sum (-(x:ℤ)) m
  rw [od.neg_pow] at s
  apply mul_left_cancel₀ (by positivity : (x:ℤ)+1≠0)
  linear_combination eq + s

theorem index_of_common_factor {g x m:ℕ} (od:Odd m) (root:g∣x+1) (layer:g∣quotient x m) : g∣m := by
  have zz := (ZMod.natCast_eq_zero_iff (x+1) g).mpr root
  push_cast at zz
  have on : -(x:ZMod g)=1 := by linear_combination -zz
  have val := (ZMod.natCast_eq_zero_iff (quotient x m) g).mpr layer
  have s : (quotient x m : ZMod g) = ∑i∈range m,(-(x:ZMod g))^i := by
    simpa using congrArg (Int.castRingHom (ZMod g)) (geom x od)
  rw [on] at s
  exact (ZMod.natCast_eq_zero_iff m g).mp (by simpa [val] using s.symm)

private theorem residue {x k:ℕ} (r:x%3=1) (od:Odd k) : quotient x k%3=1 := by
  have eq := congrArg (fun n:ℕ=>n%3) (qeq x od)
  change ((x+1)*quotient x k)%3=(x^k+1)%3 at eq
  have po : (x^k)%3=1 := by rw [Nat.pow_mod,r,one_pow]; decide
  have xp : (x+1)%3=2 := by rw [Nat.add_mod,r]
  rw [Nat.mul_mod,xp,Nat.add_mod,po] at eq
  omega

theorem dyadic_exponent {b u C t : ℕ} (hb : 1≤b) (hu : 2≤u)
    (shape : C*(2^b+1)=2^(b*u)+1) (low : C≤2^t) (high : 2^t≤2*C) :
    t=b*(u-1) := by
  let d := b*(u-1)
  let B := (2:ℕ)^b
  let Y := (2:ℕ)^d
  have split : b*u=b+d := by
    dsimp [d]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
    rw [hk,Nat.succ_sub_one,Nat.mul_succ,Nat.add_comm]
  have geom : C*(B+1)=B*Y+1 := by
    simpa only [split,pow_add,B,Y] using shape
  have ypos : 1<Y := by
    have dp : 1≤d := Nat.mul_pos (by omega) (by omega)
    exact Nat.pow_le_pow_right (by decide : 0<2) dp
  have bpos : 1≤B := Nat.one_le_pow b 2 (by decide)
  have below : C<Y := by
    by_contra! hy
    have mult := Nat.mul_le_mul_right (B+1) hy
    nlinarith only [geom,mult,ypos]
  have above : Y<2*C := by
    by_contra! hc
    have mult := Nat.mul_le_mul_right (B+1) hc
    have m := Nat.mul_le_mul_right Y bpos
    nlinarith only [geom,mult,m]
  change t=d
  rcases lt_trichotomy t d with h | e | h
  · have shift := Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤d by omega)
    rw [pow_succ] at shift
    change 2^t*2≤Y at shift
    omega
  · exact e
  · have shift := Nat.pow_le_pow_right (by decide : 0<2) (show d+1≤t by omega)
    rw [pow_succ] at shift
    change Y*2≤2^t at shift
    omega


private theorem clean_binary {b q : ℕ} (oq : Odd q) (q3 : ¬3∣q) :
    ¬3∣quotient (2^b) q := by
  intro hd
  by_cases hb : 3∣2^b+1
  · exact q3 (index_of_common_factor oq hb hd)
  have n3 : ¬3∣(2:ℕ)^b := fun h => (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
  have r : (2:ℕ)^b % 3 = 1 := by omega
  have val := residue r oq
  omega

private theorem five_seed {e:ℕ} (he : e%4=2) : 5∣1+3^e := by
  apply (ZMod.natCast_eq_zero_iff _ 5).mp
  push_cast
  rw [show e=4*(e/4)+2 by omega,pow_add,pow_mul,show (3:ZMod 5)^4=1 by decide,one_pow]
  decide

/-- If the geometric-quotient component does not feed a three, a large
base exponent forces a specific ordinary prime and its immediate parent.
The exponent-one base always feeds a three, independently of the size of e. -/
theorem split {a b q e : ℕ} {P : Finset ℕ} (ab : a=b*q) (hb : 1≤b) (hq : 7≤q)
    (oq : Odd q) (q3 : ¬3∣q) (he : e%4=2)
    (pr : ∀p∈P,p.Prime ∧ 3<p)
    (balance : (2^a+1)*(1+3^e)*(∏p∈P,(p+1))=2^(a+1)*3^e*(∏p∈P,p)) :
    ∃ R : Finset ℕ, R⊆P ∧ 5∉R ∧
      (∀t,t.Prime → 3<t → t∣quotient (2^b) q → t∈R) ∧
      (∀p∈R,∀t,t.Prime → 3<t → t∣p+1 → t∈R) ∧
      (∀p∈R, p∣quotient (2^b) q ∨ ∃s∈R,p∣s+1) ∧
      (∀p∈R, ¬p∣(2^b+1)*(1+3^e)) ∧
      ((∃p∈R,3∣p+1) ∨
        (b≠1 ∧ (3≤b → (b+1).Prime ∧ Even b ∧
          (b=4 ∨ 7≤b → 2^(b+1)-1∈R ∧ 2^(b+2)-3∈R)) ∧
          quotient (2^b) q * (∏p∈R,(p+1)) = 2^(b*(q-1)) * (∏p∈R,p))) := by
  classical
  let G := quotient (2^b) q
  let F := (2^b+1)*(1+3^e)
  let M := 2^(a+1)*3^e
  have shape : (2^b+1)*G=2^a+1 := by
    rw [ab,pow_mul]
    exact qeq _ oq
  have full : F*G*(∏p∈P,(p+1))=M*(∏p∈P,p) := by
    dsimp only [F,M]
    rw [show (2^b+1)*(1+3^e)*G=((2^b+1)*G)*(1+3^e) by ring,shape]
    exact balance
  obtain ⟨L,R,dis,un,C,D,cd,left,right⟩ := SevenComponents.partition_source P F G M pr full
  have lP : L⊆P := fun p hp => un ▸ mem_union_left R hp
  have rP : R⊆P := fun p hp => un ▸ mem_union_right L hp
  have only (t : ℕ) (pt : t.Prime) (tbig : 3<t) : ¬t∣M := by
    intro h
    rcases pt.dvd_mul.mp h with h|h
    · have eq := (Nat.prime_dvd_prime_iff_eq pt Nat.prime_two).mp (pt.dvd_of_dvd_pow h)
      omega
    · have eq := (Nat.prime_dvd_prime_iff_eq pt Nat.prime_three).mp (pt.dvd_of_dvd_pow h)
      omega
  have inside (Z : Finset ℕ) (sub : Z⊆P) (A B t : ℕ) (dB : B∣M)
      (bal : A*(∏p∈Z,(p+1))=B*(∏p∈Z,p)) (pt : t.Prime) (tbig : 3<t)
      (dv : t∣A*(∏p∈Z,(p+1))) : t∈Z := by
    rw [bal] at dv
    rcases pt.dvd_mul.mp dv with bad|ok
    · exact False.elim (only t pt tbig (bad.trans dB))
    obtain ⟨s,hs,ts⟩ := (pt.prime.dvd_finsetProd_iff _).mp ok
    have eq := (Nat.prime_dvd_prime_iff_eq pt (pr _ (sub hs)).1).mp ts
    simpa only [eq] using hs
  have dc : C∣M := cd ▸ dvd_mul_right _ _
  have dd : D∣M := cd ▸ dvd_mul_left _ _
  have fiveL : 5∈L := inside L lP F C 5 dc left (by decide) (by decide)
    (((five_seed he).mul_left (2^b+1)).mul_right _)
  refine ⟨R,rP,(fun h => Finset.disjoint_left.mp dis fiveL h),?_,?_,?_,?_,?_⟩
  · intro t pt big dv
    exact inside R rP G D t dd right pt big (dv.mul_right _)
  · intro p hp t pt big dv
    exact inside R rP G D t dd right pt big
      ((dv.trans (dvd_prod_of_mem (fun v:ℕ=>v+1) hp)).mul_left G)
  · intro p hp
    have div : p∣D*(∏s∈R,s) := (dvd_prod_of_mem (fun s:ℕ=>s) hp).mul_left D
    rw [←right] at div
    rcases (pr p (rP hp)).1.dvd_mul.mp div with h|h
    · exact Or.inl h
    · exact Or.inr (((pr p (rP hp)).1.prime.dvd_finsetProd_iff _).mp h)
  · intro p hp d
    have pp := pr p (rP hp)
    exact Finset.disjoint_left.mp dis (inside L lP F C p dc left pp.1 pp.2 (d.mul_right _)) hp
  by_cases donor : ∃p∈R,3∣p+1
  · exact Or.inl donor
  right
  have rpr (p) (hp:p∈R) := pr p (rP hp)
  have n3D : ¬3∣D := by
    intro h
    have dv : 3∣G*(∏p∈R,(p+1)) := right ▸ h.mul_right _
    rcases Nat.prime_three.dvd_mul.mp dv with bad|good
    · exact clean_binary oq q3 bad
    obtain ⟨p,hp,dv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp good
    exact donor ⟨p,hp,dv⟩
  have mpos : 0<M := by dsimp [M]; positivity
  have dpos := Nat.pos_of_dvd_of_pos dd mpos
  let v := D.primeFactorsList.length
  have dform : D=2^v := Nat.eq_prime_pow_of_unique_prime_dvd dpos.ne' (by
    intro t pt ht
    by_contra neq
    have n3 : t≠3 := fun eq => n3D (eq ▸ ht)
    have small := pt.two_le
    exact only t pt (by omega) (ht.trans dd))
  have lo := SevenComponents.source_le (fun p h => (rpr p h).1.pos) right
  have lf := SevenComponents.source_le (fun p h => (pr p (lP h)).1.pos) left
  have fpos : 0<F := by dsimp [F]; positivity
  have hi : D≤2*G := by
    apply Nat.le_of_mul_le_mul_right _ fpos
    calc
      D*F ≤ D*C := Nat.mul_le_mul_left _ lf
      _ = M := (Nat.mul_comm D C).trans cd
      _ ≤ (2*G)*F := by
        dsimp only [F,M]
        rw [show 2*G*((2^b+1)*(1+3^e))=2*((2^b+1)*G)*(1+3^e) by ring,shape,pow_succ]
        nlinarith only [Nat.zero_le ((2:ℕ)^a),Nat.zero_le ((3:ℕ)^e)]
  let Y := 2^(b*(q-1))
  have splitExp : b+b*(q-1)=a := by
    rw [ab]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
    simp [Nat.mul_succ,Nat.add_comm]
  have yg : (2^b+1)*G=2^b*Y+1 := by simpa only [Y,←pow_add,splitExp] using shape
  have yy : 2^b≤Y := Nat.pow_le_pow_right (by decide) (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left b (show 1≤q-1 by omega))
  have subshape : G*(2^b+1)=2^(b*q)+1 := by
    simpa only [←ab,Nat.mul_comm G] using shape
  rw [dform] at lo hi
  have norm := dyadic_exponent hb (by omega : 2≤q) subshape lo hi
  have dy : D=Y := by rw [dform,norm]
  rw [dy] at right
  have power : ∃w:ℕ,Y=2^w := ⟨_,rfl⟩
  refine ⟨?_,?_,right⟩
  · intro b1
    subst b
    have hlarge : 64≤Y := by
      change 2^6≤2^(1*(q-1))
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact LargeThreeLayer.no_charge_base_one hlarge (by simpa using yg) rpr power right
  · intro big
    have prime : (b+1).Prime := by
      by_contra nope
      exact LargeThreeLayer.no_composite_small big nope yy yg rpr power right
    have ev : Even b := by
      have val := prime.mod_two_eq_one_iff_ne_two.mpr (show b+1≠2 by omega)
      exact ⟨b/2,by omega⟩
    refine ⟨prime,ev,fun h => LargeThreeLayer.consecutive_nodes ev ?_ yy yg rpr power right⟩
    rcases h with rfl|big
    · right
      refine ⟨rfl,?_⟩
      change 2^10≤2^(4*(q-1))
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact Or.inl big

/-- Specialization to the actual unitary-perfect-number hypotheses. -/
theorem actual {n b q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (he : n.factorization 3%4=2) (qp : q.Prime) (hq : 7≤q)
    (ab : padicValNat 2 n=b*q) :
    ∃ R : Finset ℕ, R⊆n.primeFactors ∧ (∀p∈R,3<p) ∧ 5∉R ∧
      (∀t,t.Prime → 3<t → t∣quotient (2^b) q → t∈R) ∧
      (∀p∈R,∀t,t.Prime → 3<t → t∣p+1 → t∈R) ∧
      (∀p∈R,p∣quotient (2^b) q ∨ ∃s∈R,p∣s+1) ∧
      (∀p∈R,¬p∣(2^b+1)*(1+3^(n.factorization 3))) ∧
      ((∃p∈R,3∣p+1) ∨
        (b≠1 ∧ (3≤b → (b+1).Prime ∧ Even b ∧
          (b=4 ∨ 7≤b → 2^(b+1)-1∈R ∧ 2^(b+2)-3∈R)) ∧
          quotient (2^b) q * (∏p∈R,(p+1)) = 2^(b*(q-1)) * (∏p∈R,p))) := by
  obtain ⟨entries,balance⟩ := kernel_balance_three perfect single
  have pr (p) (hp : p∈(n.primeFactors.erase 2).filter (fun r => r∉({3}:Finset ℕ))) :
      p.Prime ∧ 3<p := by
    obtain ⟨pp,n2⟩ := entries p hp
    have n3 : p≠3 := by simpa only [mem_singleton] using (mem_filter.mp hp).2
    have atLeast := pp.two_le
    exact ⟨pp,by omega⟩
  have apos := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.two_val_pos perfect
  have hb : 1≤b := by
    by_contra! bad
    have zero : b=0 := by omega
    rw [zero,zero_mul] at ab
    omega
  have q3 : ¬3∣q := fun h => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp h; omega
  obtain ⟨R,rP,rest⟩ := split ab hb hq (qp.odd_of_ne_two (by omega)) q3 he pr balance
  exact ⟨R,fun p hp => mem_of_mem_erase (mem_filter.mp (rP hp)).1,
    fun p hp => (pr p (rP hp)).2,rest⟩

end LargeThreeActual

/- A charged binary layer contains a decreasing divisor chain from a
prime of exact negative-base order q to a donor of three different from
five. For dyadic base exponents at least eight, @drdedge's congruence
excludes the forced first parent. -/

namespace LargeThreePaths
open Finset LargeThreeActual

def Edge (R : Finset ℕ) (s t : ℕ) : Prop := s∈R ∧ t∈R ∧ t<s ∧ t∣s+1

theorem roots_reach {R : Finset ℕ} {G : ℕ} (pr : ∀p∈R,p.Prime ∧ 3<p)
    (incoming : ∀p∈R,p∣G ∨ ∃s∈R,p∣s+1) {p : ℕ} (hp:p∈R) :
    ∃r∈R,r∣G ∧ Relation.ReflTransGen (Edge R) r p := by
  classical
  let cap := R.sup id
  have upper (s : ℕ) (hs:s∈R) : s≤cap := Finset.le_sup (f:=id) hs
  generalize hlevel : cap-p = level
  induction level using Nat.strong_induction_on generalizing p with
  | h level ih =>
    rcases incoming p hp with h|⟨s,hs,dv⟩
    · exact ⟨p,hp,h,Relation.ReflTransGen.refl⟩
    have ps := pr p hp
    have ss := pr s hs
    have po := ps.1.mod_two_eq_one_iff_ne_two.mpr (show p≠2 by omega)
    have so := ss.1.mod_two_eq_one_iff_ne_two.mpr (show s≠2 by omega)
    have ne : p≠s := by
      rintro rfl
      exact ps.1.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp dv)
    have le := Nat.le_of_dvd (Nat.succ_pos s) dv
    have lt : p<s := by omega
    obtain ⟨r,hr,root,path⟩ := ih (cap-s) (by have := upper s hs; omega) hs rfl
    exact ⟨r,hr,root,path.tail ⟨hs,hp,lt,dv⟩⟩

private theorem div_seed {x q : ℕ} (oq : Odd q) (r : ℕ) (rd : r∣quotient x q) :
    r∣x^q+1 := by
  have h : (x+1)*quotient x q=x^q+1 := by
    apply Nat.mul_div_cancel'
    simpa only [one_pow] using oq.nat_add_dvd_pow_add_pow x 1
  rw [←h]
  exact rd.mul_left _

theorem exact_order {r q x : ℕ} (rp : r.Prime) (qp : q.Prime) (oq : Odd q)
    (cop : ¬q∣x+1) (rd : r∣quotient x q) :
    orderOf (-(x:ZMod r))=q ∧ q∣r-1 := by
  let _ : Fact q.Prime := ⟨qp⟩
  let _ : Fact r.Prime := ⟨rp⟩
  have z := (ZMod.natCast_eq_zero_iff (x^q+1) r).mpr (div_seed oq r rd)
  push_cast at z
  have root : (-(x:ZMod r))^q=1 := by rw [oq.neg_pow]; linear_combination -z
  have apart : -(x:ZMod r)≠1 := by
    intro e
    have d : r∣x+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; linear_combination -e)
    have rq := index_of_common_factor oq d rd
    have eq := (Nat.prime_dvd_prime_iff_eq rp qp).mp rq
    exact cop (eq ▸ d)
  have ord := orderOf_eq_prime root apart
  have nz : -(x:ZMod r)≠0 := by intro h; rw [h,zero_pow qp.ne_zero] at root; exact zero_ne_one root
  exact ⟨ord,ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)⟩

def exceptional (b : ℕ) : Prop :=
  7≤b ∧ (¬(b+1).Prime ∨ ¬(2^(b+1)-1).Prime ∨ ¬(2^(b+2)-3).Prime)

theorem dyadic_exceptional {k : ℕ} (hk : 3≤k) : exceptional (2^k) := by
  let b := 2^k
  have B : 8≤b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hk
  refine ⟨by omega,?_⟩
  by_cases h : (b+1).Prime
  · right; right
    intro prime
    by_cases big : 100≤b
    · have m := SevenComponents.first_parent_mod (r:=k) (by omega) big rfl h
      let s := 2^(b+2)-3
      have sz : 16≤(2:ℕ)^(b+2) :=
        Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 4≤b+2)
      have eq : s+3=2^(b+2) := Nat.sub_add_cancel (by omega)
      have zz := congrArg (fun t:ℕ => (t:ZMod 11)) eq
      push_cast at zz
      rw [m] at zz
      have dvd : 11∣s := (ZMod.natCast_eq_zero_iff s 11).mp (by linear_combination zz)
      have es : 11=s := (Nat.prime_dvd_prime_iff_eq (by decide) prime).mp dvd
      omega
    · have small : k≤6 := by
        by_contra! more
        have lim : 128≤b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 7≤k)
        omega
      rcases (by omega : k=3 ∨ k=4 ∨ k=5 ∨ k=6) with rfl|rfl|rfl|rfl
      · exact (by decide : ¬Nat.Prime 9) h
      · change Nat.Prime 262141 at prime
        have divisor : 11∣262141 := ⟨23831,by decide⟩
        have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) prime).mp divisor
        omega
      · exact (by decide : ¬Nat.Prime 33) h
      · exact (by decide : ¬Nat.Prime 65) h
  · exact Or.inl h


end LargeThreePaths

/- The pure layer at b=4 is impossible. Graham's path bound, in the
weighted form imported by @drdedge, allows individual treatment of the
two smallest possible Mersenne terminals, 31 and 127. The next terminal
exponent is at least 13. The numerical constants below are exact. -/

namespace ThreePureFour
open Finset SevenFrontier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def W (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1)
private def weight (p : ℕ) : ℚ :=
  if p=31 then 2048/1947 else if p=61 then 1984/1947 else
  if p=487 then 1952/1947 else if p=127 then 112/111 else W p

private theorem bounds {p : ℕ} (hp : p.Prime) :
    1+1/(p:ℚ)≤weight p ∧ weight p≤W p := by
  by_cases c1 : p=31; · subst p; norm_num [weight,W]
  by_cases c2 : p=61; · subst p; norm_num [weight,W]
  by_cases c3 : p=487; · subst p; norm_num [weight,W]
  by_cases c4 : p=127; · subst p; norm_num [weight,W]
  simpa only [weight,if_neg c1,if_neg c2,if_neg c3,if_neg c4,W]
    using (And.intro (one_add_le_B hp.two_le) (le_refl (W p)))

private theorem anti {m p : ℕ} (hi : 1 < m) (h : m ≤ p) : W p≤W m := by
  have hi' : (1:ℚ) < m := by exact_mod_cast hi
  have h' : (m:ℚ) ≤ p := by exact_mod_cast h
  dsimp [W]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem composite {t n : ℕ} (tp : t.Prime) (dv : t∣n) (lt : t<n) : ¬n.Prime :=
  fun np => (Nat.ne_of_lt lt) ((Nat.prime_dvd_prime_iff_eq tp np).mp dv)

private theorem next_cost {p c : ℕ} (hp : p.Prime) (big : 3<p)
    (nt : ¬3∣p+1) (dv : c∣p+1) (diff : ¬weight c=W c) :
    (1+1/(c:ℚ))*weight p≤weight c := by
  have no3 : ¬3∣p := fun h => by
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  have odd := hp.mod_two_eq_one_iff_ne_two.mpr (show p≠2 by omega)
  have avoid (v : ℕ) (bad : ¬v.Prime) : p≠v := fun eq => bad (eq ▸ hp)
  have wbound (m : ℕ) (hm : 1 < m) (low : m ≤ p) : weight p≤W m :=
    (bounds hp).2.trans (anti hm low)
  obtain ⟨k,hk⟩ := dv
  have mod3 : p%3=1 := by
    have h0 : p%3≠0 := fun h => no3 (Nat.dvd_of_mod_eq_zero h)
    have h2 : p%3≠2 := by
      intro h
      apply nt
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod,h]
    omega
  have pr6 : p%6=1 := by
    have h2 := Nat.mod_mod_of_dvd p (by decide : 2∣6)
    have h3 := Nat.mod_mod_of_dvd p (by decide : 3∣6)
    rw [odd] at h2
    rw [mod3] at h3
    have h6 := Nat.mod_lt p (by decide : 0<6)
    interval_cases r : p%6 <;> simp_all
  have residue (hc : c%6=1) : k%6=2 := by
    have eq := congrArg (·%6) hk
    simp only [Nat.add_mod,Nat.mul_mod,pr6,hc,Nat.mod_mod,one_mul] at eq
    exact eq.symm
  by_cases c31 : c=31
  · subst c
    have rk := residue (by decide)
    rcases (by omega : p=61 ∨ 247≤p) with rfl|large
    · norm_num [weight]
    calc
      _ ≤ (1+1/(31:ℚ))*W 247 := mul_le_mul_of_nonneg_left (wbound 247 (by decide) large) (by norm_num)
      _ ≤ _ := by norm_num [weight,W]
  by_cases c61 : c=61
  · subst c
    have rk := residue (by decide)
    have := avoid 121 (composite (t:=11) (by decide) ⟨11,by decide⟩ (by decide))
    rcases (by omega : p=487 ∨ 853≤p) with rfl|large
    · norm_num [weight]
    calc
      _ ≤ (1+1/(61:ℚ))*W 853 := mul_le_mul_of_nonneg_left (wbound 853 (by decide) large) (by norm_num)
      _ ≤ _ := by norm_num [weight,W]
  by_cases c487 : c=487
  · subst c
    have rk := residue (by decide)
    have := avoid 973 (composite (t:=7) (by decide) ⟨139,by decide⟩ (by decide))
    calc
      _ ≤ (1+1/(487:ℚ))*W 3895 := mul_le_mul_of_nonneg_left (wbound 3895 (by decide) (by omega)) (by norm_num)
      _ ≤ _ := by norm_num [weight,W]
  by_cases c127 : c=127
  · subst c
    have rk := residue (by decide)
    have n253 := avoid 253 (composite (t:=11) (by decide) ⟨23,by decide⟩ (by decide))
    have n1015 := avoid 1015 (composite (t:=5) (by decide) ⟨203,by decide⟩ (by decide))
    calc
      _ ≤ (1+1/(127:ℚ))*W 1777 := mul_le_mul_of_nonneg_left (wbound 1777 (by decide) (by omega)) (by norm_num)
      _ ≤ _ := by norm_num [weight,W]
  exact False.elim (diff (by simp [weight,c31,c61,c487,c127]))

private theorem strip {P : Finset ℕ} {p : ℕ} (nonneg : ∀t∈P,0≤weight t)
    (one : 1≤weight p) : (∏t∈P,weight t)≤weight p*(∏t∈P.erase p,weight t) := by
  by_cases mem : p∈P
  · exact (mul_prod_erase P weight mem).symm.le
  rw [erase_eq_of_notMem mem]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right one (prod_nonneg nonneg)

theorem exclude {G Y : ℕ} {P : Finset ℕ} (big : 1024≤Y) (factor : 17*G=16*Y+1)
    (pr : ∀p∈P,p.Prime ∧ 3<p) (none : ∀p∈P,¬3∣p+1) (power : ∃v:ℕ,Y=2^v)
    (balance : G*(∏p∈P,(p+1))=Y*(∏p∈P,p)) : False := by
  classical
  have yp : 0<Y := by omega
  have floorP (p : ℕ) (hp:p∈P) : 16<p := by
    have pos : 0<∏t∈P.erase p,t := prod_pos (fun t ht => (pr t (mem_of_mem_erase ht)).1.pos)
    have inc : (∏t∈P.erase p,t)≤∏t∈P.erase p,(t+1) := prod_le_prod' (fun _ _=>Nat.le_succ _)
    have eq := balance
    rw [←mul_prod_erase P (fun t=>t+1) hp,←mul_prod_erase P (fun t=>t) hp] at eq
    have qb : G*(p+1)≤Y*p := by
      apply Nat.le_of_mul_le_mul_right _ pos
      simpa only [mul_assoc] using
        (Nat.mul_le_mul_left (G*(p+1)) inc).trans_eq (by simpa only [mul_assoc] using eq)
    by_contra! h
    have gy : G≤Y := by omega
    nlinarith only [qb,factor, Nat.mul_le_mul h (show Y-G≤Y-G by rfl),
      congrArg (·*p) (Nat.sub_add_cancel gy),Nat.sub_add_cancel gy]
  have pp (p) (hp:p∈P) : p.Prime ∧ p≠2 := ⟨(pr p hp).1,by have := (pr p hp).2; omega⟩
  have only2 (p : ℕ) (hp:p.Prime) (dv:p∣Y) : p∈({2}: Finset ℕ) := by
    obtain ⟨v,hv⟩ := power
    rw [hv] at dv
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow dv))
  have twice : (2^0+1)*G*(∏p∈P,(p+1))=2^(0+1)*Y*(∏p∈P,p) := by
    simpa [mul_assoc] using congrArg (fun t : ℕ => 2*t) balance
  obtain ⟨L,sub,leaf,low⟩ := master_gen (m:=0) pp only2 yp twice weight (fun p hp=>bounds (pr p hp).1)
    (fun p hp _ _ dv _ small => next_cost (pr p hp).1 (pr p hp).2 (none p hp) dv small)
  let A := L.erase 31
  let T := A.erase 127
  have subT {p : ℕ} (hp:p∈T) : p∈L := mem_of_mem_erase (mem_of_mem_erase hp)
  have far (p : ℕ) (hp:p∈T) : ∃k:ℕ,13≤k ∧ k%2=1 ∧ p+1=2^k := by
    have np127 : p≠127 := ne_of_mem_erase hp
    have np31 : p≠31 := ne_of_mem_erase (mem_of_mem_erase hp)
    have ordinary := pr p (sub (subT hp))
    have minP := floorP p (sub (subT hp))
    have fac (t : ℕ) (ht:t.Prime) (dv:t∣p+1) : t=2 := by
      by_contra no
      exact no (mem_singleton.mp (leaf p (subT hp) t ht no dv))
    let k := (p+1).primeFactorsList.length
    have eq : p+1=2^k := Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p) (fun ht dv => fac _ ht dv)
    have pk := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k)
      (by intro e; rw [e] at eq; norm_num at eq; omega) (by convert ordinary.1 using 1; omega)).2
    have odd := pk.mod_two_eq_one_iff_ne_two.mpr (by intro e; rw [e] at eq; norm_num at eq; omega)
    have minK : 13≤k := by
      by_contra! h
      rcases (by omega : k=1 ∨ k=3 ∨ k=5 ∨ k=7 ∨ k=9 ∨ k=11) with h|h|h|h|h|h
      · rw [h] at eq; norm_num at eq; omega
      · rw [h] at eq; norm_num at eq; omega
      · rw [h] at eq; norm_num at eq; omega
      · rw [h] at eq; norm_num at eq; omega
      · exact (by decide : ¬Nat.Prime 9) (h ▸ pk)
      · rw [h] at eq; norm_num at eq
        exact (composite (t:=23) (n:=2047) (by decide) ⟨89,by decide⟩ (by decide)) ((by omega : p=2047) ▸ ordinary.1)
    exact ⟨k,minK,odd,eq⟩
  have tail := mersenne_excess_sum (by decide : 2≤13) far
  have one (p : ℕ) (hp:p∈L) : 1≤weight p := by
    apply le_trans _ (bounds (pr p (sub hp)).1).1
    linarith [show (0:ℚ)≤1/p by positivity]
  have c1 := strip (P:=L) (p:=31) (fun p hp => zero_le_one.trans (one p hp)) (by norm_num [weight])
  have c2 := strip (P:=A) (p:=127) (fun p hp => zero_le_one.trans (one p (mem_of_mem_erase hp))) (by norm_num [weight])
  change (∏p∈L,weight p)≤weight 31*(∏p∈A,weight p) at c1
  change (∏p∈A,weight p)≤weight 127*(∏p∈T,weight p) at c2
  change (∏p∈L,weight p)≤(2048/1947:ℚ)*(∏p∈A,weight p) at c1
  change (∏p∈A,weight p)≤(112/111:ℚ)*(∏p∈T,weight p) at c2
  have ratio : (0:ℚ)≤(G:ℚ)/Y := by positivity
  have basic : 1≤((G:ℚ)/Y)*(∏p∈L,weight p) := by norm_num at low; linarith only [low]
  have bound : 1≤((2048/1947:ℚ)*(112/111)*((G:ℚ)/Y))*(∏p∈T,weight p) := by
    calc
      _ ≤ _ := basic
      _ ≤ _ := mul_le_mul_of_nonneg_left (c1.trans (mul_le_mul_of_nonneg_left c2 (by norm_num))) ratio
      _ = _ := by ring
  have gap := gap_of_prod (fun p hp => one p (subT hp)) (show (0:ℚ)≤(2048/1947:ℚ)*(112/111)*((G:ℚ)/Y) by positivity) bound
  have mass : (∑p∈T,(weight p-1))≤∑p∈T,2/((p:ℚ)-1) := by
    apply sum_le_sum
    intro p hp
    have hp' := pr p (sub (subT hp))
    have gt : (3:ℚ)<p := by exact_mod_cast hp'.2
    calc
      _ ≤ W p-1 := sub_le_sub_right (bounds hp'.1).2 1
      _ = _ := by dsimp [W]; field_simp [show (p:ℚ)-1≠0 by linarith]; ring
  have y : (1024:ℚ)≤Y := by exact_mod_cast big
  have geom : 17*(G:ℚ)=16*Y+1 := by exact_mod_cast factor
  have ratioMax : (G:ℚ)/Y≤16385/17408 := by
    apply (div_le_iff₀ (by positivity : (0:ℚ)<Y)).mpr
    linarith
  have tail' : (∑p∈T,2/((p:ℚ)-1))≤4/12285 := tail.trans_eq (by norm_num)
  linarith only [gap,mass,tail',ratioMax]

/-- A prime-index actual-layer proof only needs its pure balancing equation
and the absence of a ternary donor to invoke the exclusion. -/
theorem binary {q : ℕ} {P : Finset ℕ} (hq : 7≤q) (oq : Odd q)
    (pr : ∀p∈P,p.Prime ∧ 3<p) (none : ∀p∈P,¬3∣p+1)
    (bal : ((16^q+1)/17)*(∏p∈P,(p+1))=2^(4*(q-1))*(∏p∈P,p)) : False := by
  let Y := 2^(4*(q-1))
  have big : 1024≤Y := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 10≤4*(q-1))
  have div : 17∣16^q+1 := by simpa only [one_pow] using oq.nat_add_dvd_pow_add_pow 16 1
  have norm : 16^q=16*Y := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q≠0 by omega)
    dsimp [Y]
    rw [pow_succ,show (16:ℕ)=2^4 by decide,←pow_mul,mul_comm]
  have shape : 17*((16^q+1)/17)=16*Y+1 := (Nat.mul_div_cancel' div).trans (congrArg (·+1) norm)
  exact exclude big shape pr none ⟨_,rfl⟩ bal

end ThreePureFour

end ThreePrimeLayerProof

open ThreePrimeLayerProof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n b q hn single _large res n2 _mod18 qp hq ab G
  obtain ⟨R,support,ordinary,no5,contains,closed,incoming,other,alt⟩ :=
    LargeThreeActual.actual hn single res qp hq ab
  have primes (p) (hp:p∈R) := And.intro (Nat.prime_of_mem_primeFactors (support hp)) (ordinary p hp)
  have oq := qp.odd_of_ne_two (by omega)
  have cop : ¬q∣(2:ℕ)^b+1 := by
    intro h
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.coprime_exponent_seed hn single qp (by omega) (show q∣padicValNat 2 n by
      rw [ab]; exact dvd_mul_left _ _)
    rw [ab,pow_mul]
    exact h.trans (by simpa using oq.nat_add_dvd_pow_add_pow ((2:ℕ)^b) 1)
  refine ⟨R,?_,?_⟩
  · refine ⟨support,ordinary,no5,contains,closed,other,?_⟩
    intro p hp
    obtain ⟨r,hr,rd,path⟩ := LargeThreePaths.roots_reach primes incoming hp
    obtain ⟨ord,div⟩ := LargeThreePaths.exact_order (primes r hr).1 qp oq cop rd
    exact ⟨r,hr,rd,ord,div,path⟩
  by_cases charge : ∃p∈R,3∣p+1
  · exact Or.inl charge
  right
  rcases alt with treated|⟨one,shape,bal⟩
  · exact False.elim (charge treated)
  have blocked : b%4≠2 := by
    intro modb
    apply n2
    rw [ab,Nat.mul_mod,modb]
    have modq := qp.mod_two_eq_one_iff_ne_two.mpr (show q≠2 by omega)
    rcases (by omega : q%4=1 ∨ q%4=3) with h|h <;> rw [h]
  have apos := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.two_val_pos hn
  have bpos : 0<b := by
    by_contra! h
    rw [show b=0 by omega,zero_mul] at ab
    omega
  have b3 : 3≤b := by
    have no2 : b≠2 := by rintro rfl; exact blocked rfl
    omega
  obtain ⟨pExp,even,nodes⟩ := shape b3
  have b4 : 4∣b := by
    obtain ⟨t,ht⟩ := even
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have size : b=4 ∨ 7≤b := by omega
  obtain ⟨p1,p2⟩ := nodes size
  have noFour : b≠4 := by
    rintro rfl
    exact ThreePureFour.binary hq oq primes (fun p hp dv => charge ⟨p,hp,dv⟩) bal
  have noBig : ∀k : ℕ, 3≤k → b≠2^k := by
    intro k hk eq
    obtain ⟨_,impossible⟩ := LargeThreePaths.dyadic_exceptional hk
    rw [←eq] at impossible
    rcases impossible with h|h|h
    · exact h pExp
    · exact h (primes _ p1).1
    · exact h (primes _ p2).1
  have noEight : b≠8 := noBig 3 (by decide)
  have floor : 12≤b := by omega
  refine ⟨charge,floor,b4,pExp,p1,p2,?_,bal⟩
  intro k
  by_cases hk : 3≤k
  · exact noBig k hk
  interval_cases k <;> norm_num <;> omega
