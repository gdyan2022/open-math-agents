import FermatFixed8039LayerSuccessor
import FermatSquarefreeLayerRank
import FermatFixed8039UnconditionalTen

/-! Each odd divisor of the partner exponent supplies two distinct
ordinary primes beyond the window, counted either in that layer or
at the unique ordinary source of an additional prime. -/
namespace FermatFixed8039DoubleLayers
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatFixed8039Phase
open FermatActualExterior FermatOddSources FermatSquarefreeRow7933 FermatBinaryPartition
open FermatBand7933 FermatFixed8039DivisorCount FermatFixed8039LayerSuccessor

theorem count_with_extra {n m W H L:ℕ} {S D:Finset ℕ} (h:Branch n y m)
    (cut:∀p∈ordinary n {65537,y},p≤W → ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537)
    (cover:∀p∈ordinary n {65537,y},p≤W →p∈S) (size:S.card≤H) (bits:W≤2^L)
    (cap:H*L≤1300000)
    (ext:D⊆(outside n y).filter (fun p=>W<p))
    (off:∀p∈D,¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537)
    (other:∀p∈D,∀Q∈(half n y).primeFactors,¬p∣shift n Q) :
    (roots n y).card+2*(oddPart (n.factorization y)).divisors.card+
      (oddPart (n.factorization 65537)).divisors.card+1+D.card ≤ ((outside n y).filter (fun p=>W<p)).card:=by
  classical
  let e:=n.factorization y
  let k:=e.factorization 2
  let v:=2^k
  let t:=oddPart e
  let x:=y^v
  let C:=block x
  let I:=t.divisors
  let F:=(outside n y).filter (fun p=>W<p)
  let allowed:=F.filter (fun p=>¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537)
  let E:=allowed\D
  obtain ⟨yp,_,sq⟩:=(h.repeats y).mp (by simp)
  have ep:2≤e:=(yp.pow_dvd_iff_le_factorization h.perfect.2.ne').mp sq
  have hi:16≤k:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : e≠0)).mp (FermatFixed8039Higher.partner_phase h)
  have vd:65536∣v:=pow_dvd_pow 2 hi
  have vp:0<v:=Nat.two_pow_pos _
  have xp:y≤x:=Nat.le_self_pow vp.ne' _
  have xb:4≤x:=(by decide : 4≤y).trans xp
  have eq:v*t=e:=Nat.ordProj_mul_ordCompl_eq_self e 2
  have xo:Odd x:=(by decide : Odd y).pow
  have ot:Odd t:=Nat.not_even_iff_odd.mp (fun d=>Nat.not_dvd_ordCompl Nat.prime_two (by omega : e≠0) d.two_dvd)
  have gy:=(FermatFixed8039Rows.rows h).1
  have balance:∏i∈I,C i=half n y:=by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    have de:=FermatFixed8039LayerSuccessor.product (by omega : 1<x) xo ot
    change 2*(∏i∈I,C i)=(y^v)^t+1 at de
    rw [←pow_mul,eq] at de
    have ff:=gy.2.2.1
    rw [Nat.prod_primeFactors_of_squarefree gy.2.1] at ff
    exact de.trans (by simpa only [e,shift,add_comm (1:ℕ)] using ff)
  have gt (i:ℕ) (mi:i∈I):1<C i:=block_large xb xo (Nat.pos_of_mem_divisors mi)
  have ordinaryC {i:ℕ} (mi:i∈I) (pp:(C i).Prime):C i∈ordinary n {65537,y}:=by
    have dvd:C i∣half n y:=balance ▸ dvd_prod_of_mem C mi
    exact (mem_sdiff.mp (gy.2.2.2.1 _ (Nat.mem_primeFactors.mpr ⟨pp,dvd,gy.2.1.ne_zero⟩)).1).1
  have one {p:ℕ} (pm:p∈ordinary n {65537,y}):n.factorization p=1:=
    simple h (mem_of_mem_erase (mem_filter.mp pm).1) (ne_of_mem_erase (mem_filter.mp pm).1)
      (fun e=>(mem_filter.mp pm).2 (by simp [e])) (fun e=>(mem_filter.mp pm).2 (by simp [e]))
  have excl {Q p:ℕ} (qo:Q∈ordinary n {65537,y}) (po:p∈ordinary n {65537,y}) (hit:p∣shift n Q) :
      ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537:=by
    have qp:=mem_of_mem_erase (mem_filter.mp qo).1
    have ne {r:ℕ} (rm:r∈({65537,y}:Finset ℕ)):Q≠r:=fun v=>(mem_filter.mp qo).2 (v ▸ rm)
    have rep {r:ℕ} (rm:r∈({65537,y}:Finset ℕ)):r∈n.primeFactors:=by
      obtain ⟨pr,_,rs⟩:=(h.repeats r).mp rm
      exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self r (by decide : 2≠0)).trans rs,h.perfect.2.ne'⟩
    have off {r:ℕ} (rm:r∈n.primeFactors) (nr:Q≠r) : ¬p∣shift n r:=fun other=>
      nr (unique h.perfect (prime po).1 (prime po).2 (one po) qp rm hit other)
    exact ⟨fun d=>off (binary h) (ne_of_mem_erase (mem_filter.mp qo).1)
      (by simpa only [shift,seed,add_comm (1:ℕ)] using d),
      off (rep (by simp)) (ne (by simp)),off (rep (by simp)) (ne (by simp))⟩
  have emit (i:ℕ) (mi:i∈I) (pp:(C i).Prime):∃p∈E,p∣shift n (C i):=by
    have oc:=ordinaryC mi pp
    have oddi:Odd i:=Nat.not_even_iff_odd.mp (fun even=>ot.not_two_dvd_nat (even.two_dvd.trans (Nat.dvd_of_mem_divisors mi)))
    have found:∃p∈ordinary n {65537,y}, W<p ∧ 19423<p ∧ p∣shift n (C i):=by
      by_cases big:19423≤W
      · obtain ⟨p,pm,hi,hit⟩:=successor h vp vd oddi oc cover size bits cap
        exact ⟨p,pm,hi,big.trans_lt hi,hit⟩
      · obtain ⟨p,pm,hi,hit⟩:=successor (W:=19423) (H:=19424) (L:=15) (S:=range 19424)
            h vp vd oddi oc (fun p _ low=>mem_range.mpr (by omega)) (by simp) (by decide) (by decide)
        exact ⟨p,pm,by omega,hi,hit⟩
    obtain ⟨p,pm,high,above,hit⟩:=found
    have outsidep:p∈outside n y:=mem_sdiff.mpr ⟨pm,fun mc=>(not_le_of_gt above)
      ((show ∀j∈core,j≤19423 by decide) _ mc)⟩
    have cface:C i∈(half n y).primeFactors:=Nat.mem_primeFactors.mpr
      ⟨pp,balance ▸ dvd_prod_of_mem C mi,gy.2.1.ne_zero⟩
    exact ⟨p,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨outsidep,high⟩,excl oc pm hit⟩,
      fun inD=>other p inD (C i) cface hit⟩,hit⟩
  have eqsource:∀i∈I,∀j∈I,(C i).Prime → (C j).Prime → ∀p∈E,
      p∣shift n (C i) → p∣shift n (C j) → C i=C j:=by
    intro i mi j mj ip jp p pe a b
    have po:p∈ordinary n {65537,y}:=(mem_sdiff.mp (mem_filter.mp (mem_filter.mp (mem_sdiff.mp pe).1).1).1).1
    exact unique h.perfect (prime po).1 (prime po).2 (one po)
      (mem_of_mem_erase (mem_filter.mp (ordinaryC mi ip)).1)
      (mem_of_mem_erase (mem_filter.mp (ordinaryC mj jp)).1) a b
  have doubled:=FermatSquarefreeLayerRank.two_per C gy.2.1 balance gt (fun Q p=>p∣shift n Q) emit eqsource
  have allowedD:D⊆allowed:=fun p dp=>mem_filter.mpr ⟨ext dp,off p dp⟩
  have far:=FermatFixed8039UnconditionalTen.additional h cut (show allowed⊆F from filter_subset _ _)
    (fun _ pe=>(mem_filter.mp pe).2)
  change (roots n y).card+(half n y).primeFactors.card+(half n 65537).primeFactors.card+allowed.card≤F.card at far
  have sum:E.card+D.card=allowed.card:=card_sdiff_add_card_eq_card allowedD
  have fixed:=FermatFixed8039LayerBonus.bonus h
  change (roots n y).card+2*I.card+(oddPart (n.factorization 65537)).divisors.card+1+D.card ≤ F.card
  omega

theorem count {n m W H L:ℕ} {S:Finset ℕ} (h:Branch n y m)
    (cut:∀p∈ordinary n {65537,y},p≤W → ¬p∣seed n ∧ ¬p∣shift n y ∧ ¬p∣shift n 65537)
    (cover:∀p∈ordinary n {65537,y},p≤W →p∈S) (size:S.card≤H) (bits:W≤2^L)
    (cap:H*L≤1300000) :
    (roots n y).card+2*(oddPart (n.factorization y)).divisors.card+
      (oddPart (n.factorization 65537)).divisors.card+1 ≤ ((outside n y).filter (fun p=>W<p)).card:=by
  simpa only [card_empty,Nat.add_zero] using
    count_with_extra (D:=∅) h cut cover size bits cap (empty_subset _)
      (by simp) (by simp)

end FermatFixed8039DoubleLayers
#print axioms FermatFixed8039DoubleLayers.count_with_extra
#print axioms FermatFixed8039DoubleLayers.count
