import FermatSymbolicOddLayers
import FermatFixed8039EscapingChild

/-! Every odd-index partner layer is large. A layer consisting of one
ordinary prime has a successor outside the given finite pool. -/
namespace FermatFixed8039LayerSuccessor
open Finset Polynomial FermatSymbolicCyclotomicPair FermatSymbolicOddLayers
open FermatFixed8039Phase FermatK4MultiplierWindow FermatActualExterior FermatOddSources
open FermatFixed8039EscapingChild

noncomputable def block (x d:ℕ):ℕ:=if d=1 then (x+1)/2 else value x (2*d)

private theorem twice_one {x:ℕ} (xo:Odd x) : 2*block x 1=x+1:=by
  simp only [block,if_true]
  exact Nat.mul_div_cancel' xo.add_one.two_dvd

theorem product {x t:ℕ} (xb:1<x) (xo:Odd x) (to1:Odd t) :
    2*(∏d∈t.divisors,block x d)=x^t+1:=by
  have mem:1∈t.divisors:=Nat.mem_divisors.mpr ⟨one_dvd _,to1.pos.ne'⟩
  have first:value x (2*1)=x+1:=by
    unfold value
    rw [Nat.mul_one,cyclotomic_two,eval_add,eval_X,eval_one]
    exact Int.natAbs_natCast (x+1)
  have rest:(∏d∈t.divisors.erase 1,block x d)=∏d∈t.divisors.erase 1,value x (2*d):=by
    apply prod_congr rfl
    intro d md
    exact if_neg (ne_of_mem_erase md)
  have all:=FermatSymbolicOddLayers.product xb to1
  rw [←mul_prod_erase _ _ mem] at all ⊢
  rw [←mul_assoc,twice_one xo,rest]
  rwa [first] at all

private theorem miss {A Q r:ℕ} (eq:2*A=Q+1) (mod:Q≡1 [MOD r]) (off:¬r∣2) : ¬r∣A:=by
  intro d
  have div:r∣Q+1:=eq ▸ dvd_mul_of_dvd_right d 2
  have same:Q+1≡2 [MOD r]:=mod.add_right 1
  exact off ((same.dvd_iff (dvd_refl r)).mp div)

theorem block_large {x d:ℕ} (xb:4≤x) (xo:Odd x) (dp:0<d) : 1<block x d:=by
  by_cases eq:d=1
  · subst d
    have:=twice_one xo
    omega
  rw [block,if_neg eq]
  have lo:=sub_one_lt_natAbs_cyclotomic_eval (n:=2*d) (q:=x) (by omega) (by omega)
  change x-1<value x (2*d) at lo
  omega

private theorem factorial_room {x Q A g v:ℕ} (ex:x=y^v) (high:65536≤v) (size:x≤Q)
    (eq:2*A=Q+1) (room:g+2<20*65536) : 2^g<A:=by
  have lb:2^(20*v)≤x:=by rw [ex,pow_mul]; exact Nat.pow_le_pow_left (by decide : 2^20≤y) v
  have e:g+1<20*v:=by omega
  have hi:=Nat.pow_lt_pow_right (by decide : 1<2) e
  rw [pow_succ] at hi
  omega

theorem successor {n m W H L v d:ℕ} {S:Finset ℕ} (h:Branch n y m)
    (vp:0<v) (div:65536∣v) (odd:Odd d)
    (ord:block (y^v) d∈ordinary n {65537,y})
    (cover:∀p∈ordinary n {65537,y},p≤W →p∈S) (size:S.card≤H) (bits:W≤2^L) (cap:H*L≤1300000) :
    ∃p∈ordinary n {65537,y},W<p ∧ p∣shift n (block (y^v) d):=by
  let x:=y^v
  let Q:=block x d
  have xo:Odd x:=(by decide : Odd y).pow
  by_cases eq:d=1
  · subst d
    exact component h ord vp div (twice_one xo).symm cover size bits cap (by decide)
  have large:1<d:=by have:=odd.pos; omega
  have vx:y≤x:=Nat.le_self_pow vp.ne' _
  have xb:4≤x:=(by decide : 4≤y).trans vx
  have ix:1≤x:=by omega
  have sizeQ:x≤Q:=by
    have lb:=sub_one_lt_natAbs_cyclotomic_eval (n:=2*d) (q:=x) (by omega) (by omega)
    change x-1<value x (2*d) at lb
    change x≤block x d
    rw [block,if_neg eq]
    omega
  let A:=(Q+1)/2
  have qo:Odd Q:=(prime ord).1.odd_of_ne_two (prime ord).2
  have form:2*A=Q+1:=Nat.mul_div_cancel' qo.add_one.two_dvd
  have lift {r:ℕ} (xr:x≡1 [MOD r]):Q≡1 [MOD r]:=by
    change block x d≡1 [MOD r]
    rw [block,if_neg eq]
    exact residue_one ix odd large xr
  have r4:=lift (by simpa only [one_pow] using (show y≡1 [MOD 4] by decide).pow v)
  have no2:¬2∣A:=by change Q%4=1%4 at r4; omega
  have ry:Q≡1 [MOD y]:=by
    change block x d≡1 [MOD y]
    rw [block,if_neg eq]
    exact residue_zero ix large (dvd_pow_self y vp.ne')
  have rz:Q≡1 [MOD 65537]:=by
    apply lift
    let _ : Fact (Nat.Prime 65537):=⟨by norm_num1⟩
    have nz:(y:ZMod 65537)≠0:=by decide
    have period:(y:ZMod 65537)^65536=1:=ZMod.pow_card_sub_one_eq_one nz
    obtain ⟨j,je⟩:=div
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    change ((y^v:ℕ):ZMod 65537)=1
    rw [Nat.cast_pow,je,pow_mul,period,one_pow]
  have huge:=factorial_room (x:=x) rfl (Nat.le_of_dvd vp div) sizeQ form
    (by decide : 1300000+2<20*65536)
  exact ordinary_successor h ord form no2 (miss form ry (by decide)) (miss form rz (by decide))
    cover size bits cap huge

end FermatFixed8039LayerSuccessor
#print axioms FermatFixed8039LayerSuccessor.product
#print axioms FermatFixed8039LayerSuccessor.successor
