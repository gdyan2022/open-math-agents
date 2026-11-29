import CommonSupplierRows

/-! The binary branch a = 16m, m odd, in the two-repeat window.
The 65537 valuation in 2^a+1 equals one. Its ordinary odd source
either exceeds one billion or is 262147. The next possible small
source is 116917561. A short chain reaching the other repeated prime
forces its exponent to be four modulo eight. This file also excludes
seven dyadic phases of the 65537 exponent and bounds prime factors of
its shifted power. The prime-index quotient reuses the method of
@AlfredMelson, and the adjacent supplier trees are due to the authors
of #39881 and #44980. The binary exponent bound remains open. -/

namespace F64GlobalValuation
open Finset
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

end F64GlobalValuation

namespace F64FixedDepth
open Finset F64GlobalValuation
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
private theorem qeq (x : ℕ) {m : ℕ} (od : Odd m) : (x+1)*quotient x m=x^m+1 := by
  apply Nat.mul_div_cancel'
  simpa only [one_pow] using od.nat_add_dvd_pow_add_pow x 1

private theorem positive (x : ℕ) {m : ℕ} (od : Odd m) : quotient x m≠0 := by
  intro bad
  have eq := qeq x od
  rw [bad,mul_zero] at eq
  omega

private theorem residue {x k:ℕ} (r:x%3=1) (od:Odd k) : quotient x k%3=1 := by
  have eq := congrArg (fun n:ℕ=>n%3) (qeq x od)
  change ((x+1)*quotient x k)%3=(x^k+1)%3 at eq
  have po : (x^k)%3=1 := by rw [Nat.pow_mod,r,one_pow]; decide
  have xp : (x+1)%3=2 := by rw [Nat.add_mod,r]
  rw [Nat.mul_mod,xp,Nat.add_mod,po] at eq
  omega

private theorem complementary {t p : ℕ} (rt : t%3=1) (pp : p.Prime) (pr : p%3=2)
    (od : Odd (t.factorization p)) : ∃q:ℕ,q.Prime ∧ q∣t ∧ q%3=2 ∧ q≠p := by
  let u := t / p^(t.factorization p)
  have de := Nat.ordProj_mul_ordCompl_eq_self t p
  change p^(t.factorization p)*u=t at de
  have square : (p^2)%3=1 := by rw [Nat.pow_mod,pr]
  have exponent : (p^(t.factorization p))%3=2 := by
    obtain ⟨j,hj⟩ := od
    rw [hj,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod,square,one_pow,pr]
    decide
  have remainder : u%3=2 := by
    have eq := congrArg (fun k:ℕ=>k%3) de
    change (p^(t.factorization p)*u)%3 = t%3 at eq
    rw [Nat.mul_mod,exponent,rt] at eq
    omega
  obtain ⟨q,qp,qu,qr⟩ := exists_prime_mod3 u remainder
  have dv : u∣t := de ▸ dvd_mul_left _ _
  have no := Nat.not_dvd_ordCompl pp (show t≠0 by omega)
  refine ⟨q,qp,qu.trans dv,qr,?_⟩
  rintro rfl
  exact no qu


private theorem fixed_val (x : ℕ) {k t : ℕ} (ok : Odd k) (tp : t.Prime) (ot : Odd t)
    (div : t∣x+1) : (quotient x k).factorization t=k.factorization t := by
  let _ : Fact t.Prime := ⟨tp⟩
  have no : ¬t∣x := fun d => tp.not_dvd_one (by simpa using Nat.dvd_sub div d)
  have lift := padicValNat.pow_add_pow (x:=x) (y:=1) ot div no (n:=k) ok
  rw [one_pow,←qeq x ok,padicValNat.mul (by omega : x+1≠0) (positive x ok)] at lift
  rw [Nat.factorization_def _ tp,Nat.factorization_def _ tp]
  omega

private theorem witness (x : ℕ) {t : ℕ} (tp : t.Prime) (ot : Odd t) (rt : t%3=2)
    (div : t∣x+1) (res : x%3=1) : ∃p:ℕ,p.Prime ∧ p∣quotient x t ∧ p%3=2 ∧ p≠t := by
  have val := fixed_val x (k:=t) ot tp ot div
  rw [tp.factorization_self] at val
  exact complementary (residue res ot) tp rt (by rw [val]; decide)

private theorem carry (b : ℕ) {m d : ℕ} (om : Odd m) (div : d∣m) : b^d+1 ∣ b^m+1 := by
  obtain ⟨k,mk⟩ := div
  have ok := (Nat.odd_mul.mp (mk ▸ om)).2
  rw [mk,pow_mul]
  simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (b^d) 1

private theorem source {b m t : ℕ} (om : Odd m) (tp : t.Prime) (ot : Odd t) (rt : t%3=2)
    (tb : t∣b+1) (rb : b%3=1) (dv : t∣m) :
    ∃p:ℕ,p.Prime ∧ p∣quotient b t ∧ p%3=2 ∧ p≠t ∧ p∣b^m+1 := by
  obtain ⟨p,pp,pd,pr,pn⟩ := witness b tp ot rt tb rb
  have inner : quotient b t ∣ b^t+1 := by rw [←qeq b ot]; exact dvd_mul_left _ _
  exact ⟨p,pp,pd,pr,pn,pd.trans (inner.trans (carry b om dv))⟩

theorem layer_order {b m t : ℕ} (om : Odd m) (tp : t.Prime) (ot : Odd t) (rt : t%3=2)
    (tb : t∣b+1) (rb : b%3=1) (dv : t∣m) :
    ∃p:ℕ,p.Prime ∧ p%3=2 ∧ p≠t ∧ p∣b^m+1 ∧ orderOf (-(b:ZMod p))=t ∧ t∣p-1 := by
  obtain ⟨p,pp,pd,pr,pn,ps⟩ := source om tp ot rt tb rb dv
  have first : p∣b^t+1 := by rw [←qeq b ot]; exact pd.trans (dvd_mul_left _ _)
  have z := (ZMod.natCast_eq_zero_iff (b^t+1) p).mpr first
  push_cast at z
  have root : (-(b:ZMod p))^t=1 := by rw [ot.neg_pow]; linear_combination -z
  have apart : -(b:ZMod p)≠1 := by
    intro same
    have fp : p∣b+1 := (ZMod.natCast_eq_zero_iff (b+1) p).mp (by push_cast; linear_combination -same)
    exact pn ((Nat.prime_dvd_prime_iff_eq pp tp).mp (index_of_common_factor ot fp pd))
  let _ : Fact t.Prime := ⟨tp⟩
  have ord := orderOf_eq_prime root apart
  let _ : Fact p.Prime := ⟨pp⟩
  have nx : -(b:ZMod p)≠0 := by
    intro x
    rw [x,orderOf_zero] at ord
    exact tp.ne_zero ord.symm
  exact ⟨p,pp,pr,pn,ps,ord,ord ▸ ZMod.orderOf_dvd_card_sub_one nx⟩

end F64FixedDepth

/- A primitive dyadic layer of the 65537-component cannot contain two
distinct odd prime factors congruent to two modulo three when there are
only two repeated odd primes. The paired factor test works with an
arbitrary composite block. The modular iteration follows the certificate
of @jaredsaintaubin for the actual Fermat numbers in #52513. -/
namespace FermatK4LayerSplit
open Finset FermatOddSources
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

def sqmod (a m k : ℕ) := (fun x:ℕ=>x*x%m)^[k] (a%m)

theorem correct (a m k : ℕ) : sqmod a m k=a^(2^k)%m := by
  unfold sqmod
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ (2:ℕ) k,pow_mul,pow_two]
    exact (Nat.mul_mod _ _ _).symm

theorem split {X b h : ℕ} (br : b%3=2) (xr : X%3=2) (x4 : X%4=2)
    (cop : b.Coprime h) (cert : X%(2*b*b)=2*b*h) :
    ∃p q:ℕ,p.Prime ∧ q.Prime ∧ p≠2 ∧ q≠2 ∧ p%3=2 ∧ q%3=2 ∧ p≠q ∧ p∣X ∧ q∣X := by
  let k := X/(2*b*b)
  let v := h+b*k
  have dec : X=2*b*v := by
    have eq := Nat.mod_add_div X (2*b*b)
    rw [cert] at eq
    rw [←eq]
    change 2*b*h+2*b*b*(X/(2*b*b))=2*b*(h+b*(X/(2*b*b)))
    ring
  have r : (2*b)%3=1 := by omega
  have vr : v%3=2 := by
    rw [dec,Nat.mul_mod,r,one_mul,Nat.mod_mod] at xr
    exact xr
  obtain ⟨p,pp,dp,pr⟩ := exists_prime_mod3 b br
  obtain ⟨q,qp,dq,qr⟩ := exists_prime_mod3 v vr
  have nod (x : ℕ) (y : ℕ) (c : X=2*x*y) : ¬2∣x := by
    rintro ⟨j,hj⟩
    have dv : 4∣X := ⟨j*y,by rw [c,hj]; ring⟩
    omega
  have nb := nod b v dec
  have nv := nod v b (by rw [dec]; ring)
  refine ⟨p,q,pp,qp,(fun eq=>nb (eq ▸ dp)),(fun eq=>nv (eq ▸ dq)),pr,qr,?_,?_,?_⟩
  · intro same
    have dv : p∣v := same.symm ▸ dq
    have dh : p∣h := (Nat.dvd_add_left (dp.mul_right k)).mp dv
    exact pp.not_dvd_one (cop ▸ Nat.dvd_gcd dp dh)
  · rw [dec]
    exact (dp.mul_left 2).trans (dvd_mul_right _ _)
  · rw [dec]
    exact dq.mul_left _

theorem single {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈({65537,y}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (large : 25000≤y) (three : 3∣n) (five : 5∣n) (nineteen : 19∣n) :
    ∀p:ℕ,p.Prime → p≠2 → p%3=2 → p∣shift n 65537 → p=y := by
  have qm := (spec 65537).mp (by simp)
  have node := Nat.mem_primeFactors.mpr ⟨qm.1,(dvd_pow_self 65537 (by decide : 2≠0)).trans qm.2.2,hn.2.ne'⟩
  have simpVal {p : ℕ} (pp : p.Prime) (nr : p≠2) (dv : p∣n) (first : p≠65537) (second : p≠y) :
      n.factorization p=1 := by
    have pos := pp.factorization_pos_of_dvd hn.2.ne' dv
    by_contra! ne
    have m := (spec p).mpr ⟨pp,nr,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    simp only [mem_insert,mem_singleton,first,second,or_self] at m
  have threeE := simpVal Nat.prime_three (by decide) three (by decide) (by omega)
  have fiveE := simpVal (by decide : Nat.Prime 5) (by decide) five (by decide) (by omega)
  have nineE := simpVal (by decide : Nat.Prime 19) (by decide) nineteen (by decide) (by omega)
  have pf {p : ℕ} (pp : p.Prime) (d : p∣n) := Nat.mem_primeFactors.mpr ⟨pp,d,hn.2.ne'⟩
  have ds : 5∣shift n 19 := by rw [shift,nineE,pow_one]; decide
  have noFive : ¬5∣shift n 65537 := fun h=>(by decide : (65537:ℕ)≠19)
    (unique hn (by decide) (by decide) fiveE node (pf (by decide) nineteen) h ds)
  intro p pp p2 r dv
  have mn := mem_of_mem_erase (member hn node pp p2 dv)
  have notOwn : p≠65537 := by
    intro eq
    have fac := (qm.1.pow_dvd_iff_le_factorization hn.2.ne').mp qm.2.2
    have step := dvd_pow_self 65537 (by omega : n.factorization 65537≠0)
    rw [eq] at dv
    change 65537∣1+65537^n.factorization 65537 at dv
    have d1 : 65537∣1 := (Nat.dvd_add_left step).mp dv
    exact qm.1.not_dvd_one d1
  by_contra ne
  have one := simpVal pp p2 (Nat.dvd_of_mem_primeFactors mn) notOwn ne
  have hit : 3∣shift n p := by rw [shift,one,pow_one]; omega
  have past : 3∣shift n 5 := by rw [shift,fiveE,pow_one]; decide
  have eq := unique hn Nat.prime_three (by decide) threeE mn (pf (by decide) five) hit past
  exact noFive (eq ▸ dv)

theorem rule {n y s b h : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈({65537,y}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (large : 25000≤y) (three : 3∣n) (five : 5∣n) (nineteen : 19∣n) (pos : 0<s)
    (br : b%3=2) (cop : b.Coprime h)
    (cert : (sqmod 65537 (2*b*b) s+1)%(2*b*b)=2*b*h) :
    n.factorization 65537%(2*2^s)≠2^s := by
  intro phase
  let b0 := 2^s
  have eq : n.factorization 65537=b0*(2*(n.factorization 65537/(2*b0))+1) := by
    have hdiv := Nat.mod_add_div (n.factorization 65537) (2*b0)
    change n.factorization 65537%(2*b0)=b0 at phase
    rw [phase] at hdiv
    calc _ = b0+2*b0*(n.factorization 65537/(2*b0)) := hdiv.symm
         _ = _ := by ring
  have odd : Odd (2*(n.factorization 65537/(2*b0))+1) := ⟨_,rfl⟩
  let X := 65537^b0+1
  have dv : X∣shift n 65537 := by
    have d := odd.nat_add_dvd_pow_add_pow (65537^b0) 1
    simpa only [X,shift,one_pow,←pow_mul,←eq,add_comm 1] using d
  have twoexp : 2∣b0 := dvd_pow_self 2 (by omega : s≠0)
  obtain ⟨m,hm⟩ := twoexp
  have p3 := (show (65537:ℕ)^2≡1 [MOD 3] by decide).pow m
  rw [one_pow,←pow_mul,←hm] at p3
  have p4 := (show (65537:ℕ)≡1 [MOD 4] by decide).pow b0
  rw [one_pow] at p4
  have xr : X%3=2 := by change 65537^b0%3=1%3 at p3; dsimp only [X]; omega
  have x4 : X%4=2 := by change 65537^b0%4=1%4 at p4; dsimp only [X]; omega
  have cer : X%(2*b*b)=2*b*h := by
    rw [correct] at cert
    change (65537^b0+1)%(2*b*b)=_
    simpa only [Nat.mod_add_mod] using cert
  obtain ⟨p,q,pp,qp,np,nq,pr,qr,ne,dr,ds⟩ := split br xr x4 cop cer
  have only := single hn spec large three five nineteen
  exact ne ((only p pp np pr (dr.trans dv)).trans (only q qp nq qr (ds.trans dv)).symm)

end FermatK4LayerSplit

/- Seven primitive-phase exclusions for the 65537 component. Each row
uses a composite-block-compatible modular certificate. -/
namespace FermatK4LayerPhases
open Finset FermatK4LayerSplit
def phases : Finset ℕ := {67,74,97,193,205,212,289}

set_option maxRecDepth 4000 in
theorem excluded {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈({65537,y}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (large : 25000≤y) (three : 3∣n) (five : 5∣n) (nineteen : 19∣n) :
    ∀s∈phases,n.factorization 65537%(2*2^s)≠2^s := by
  intro s mem
  simp only [phases,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rule (b:=13576803638250229989377) (h:=9431972306546588842910) hn spec large three five nineteen (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule (b:=1095589024025757689577473) (h:=558883393195918354425039) hn spec large three five nineteen (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule (b:=13627243952453466066089559457793) (h:=4695669029335550577778424489949) hn spec large three five nineteen (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule (b:=4092670331472115858020934703931398503298735749790550502408193) (h:=487981750135515377180094228699834705909921597889610288779295) hn spec large three five nineteen (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule (b:=9050275065266633231852330504065427777405047260984689248417349633) (h:=2571316797421434750580832633501438626137318617323766526632244252) hn spec large three five nineteen (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule (b:=1763980885448332877190126963701479741341492847959197613509708873729) (h:=857785336877781622370923814582656222782409381595647753736178571486) hn spec large three five nineteen (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  · exact rule (b:=13925050619474025980350702948110983522812772222325736088332991353008465916350934514925569) (h:=10956473158690819195334788085811980526181241629518069071112049669877671710232951056003630) hn spec large three five nineteen (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end FermatK4LayerPhases

/- All odd prime factors of the primitive 65537 layer are at least
seventeen million in the high branch of the reduction of
@kennedygraham67-sketch. The only exceptions inside the finite window
have the previously excluded dyadic indices 15 and 17. The test does
not require trial division, or even primality of the tested integers. -/
namespace FermatK4LayerFloor
open FermatK4LayerSplit
private def value (i : ℕ) := 1+16384*i
private def check (b : ℕ) : Prop := ∀j:Fin 32,let i:=32*b+j.val
  i<1038 → let p:=value i
  sqmod 65537 p 13≠1 → sqmod 65537 p 24=1 → p=786433 ∨ p=3604481
private instance (b : ℕ) : Decidable (check b) := by unfold check; infer_instance
private theorem row0 : check 0 := by decide +kernel
private theorem row1 : check 1 := by decide +kernel
private theorem row2 : check 2 := by decide +kernel
private theorem row3 : check 3 := by decide +kernel
private theorem row4 : check 4 := by decide +kernel
private theorem row5 : check 5 := by decide +kernel
private theorem row6 : check 6 := by decide +kernel
private theorem row7 : check 7 := by decide +kernel
private theorem row8 : check 8 := by decide +kernel
private theorem row9 : check 9 := by decide +kernel
private theorem row10 : check 10 := by decide +kernel
private theorem row11 : check 11 := by decide +kernel
private theorem row12 : check 12 := by decide +kernel
private theorem row13 : check 13 := by decide +kernel
private theorem row14 : check 14 := by decide +kernel
private theorem row15 : check 15 := by decide +kernel
private theorem row16 : check 16 := by decide +kernel
private theorem row17 : check 17 := by decide +kernel
private theorem row18 : check 18 := by decide +kernel
private theorem row19 : check 19 := by decide +kernel
private theorem row20 : check 20 := by decide +kernel
private theorem row21 : check 21 := by decide +kernel
private theorem row22 : check 22 := by decide +kernel
private theorem row23 : check 23 := by decide +kernel
private theorem row24 : check 24 := by decide +kernel
private theorem row25 : check 25 := by decide +kernel
private theorem row26 : check 26 := by decide +kernel
private theorem row27 : check 27 := by decide +kernel
private theorem row28 : check 28 := by decide +kernel
private theorem row29 : check 29 := by decide +kernel
private theorem row30 : check 30 := by decide +kernel
private theorem row31 : check 31 := by decide +kernel
private theorem row32 : check 32 := by decide +kernel

private theorem certificate (i : ℕ) (hi : i<1038) (a : sqmod 65537 (value i) 13≠1)
    (b : sqmod 65537 (value i) 24=1) : value i=786433 ∨ value i=3604481 := by
  have table (k : Fin 33) : check k.val := by
    fin_cases k
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
    · exact row16
    · exact row17
    · exact row18
    · exact row19
    · exact row20
    · exact row21
    · exact row22
    · exact row23
    · exact row24
    · exact row25
    · exact row26
    · exact row27
    · exact row28
    · exact row29
    · exact row30
    · exact row31
    · exact row32
  let k : Fin 33 := ⟨i/32,by omega⟩
  let r : Fin 32 := ⟨i%32,Nat.mod_lt _ (by decide)⟩
  have eq : 32*k.val+r.val=i := by dsimp [k,r]; omega
  have h := table k r
  dsimp only at h
  rw [eq] at h
  exact h hi a b

private theorem late {p s t : ℕ} (st : s ≤ t) (h : (65537:ZMod p)^(2^s)=1) :
    (65537:ZMod p)^(2^t)=1 := by
  obtain ⟨u,hu⟩ := Nat.pow_dvd_pow 2 st
  rw [hu,pow_mul,h,one_pow]

private theorem one_iff {p s : ℕ} (large : 1<p) :
    sqmod 65537 p s=1 ↔ (65537:ZMod p)^(2^s)=1 := by
  rw [correct]
  have cast := ZMod.natCast_eq_natCast_iff' ((65537:ℕ)^(2^s)) 1 p
  simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,Nat.mod_eq_of_lt large] using cast.symm

theorem floor {p s : ℕ} (pp : p.Prime) (p2 : p≠2) (low : 13 ≤ s) (not15 : s≠15)
    (not17 : s≠17) (div : p∣1+65537^(2^s)) : 17000000 ≤ p := by
  by_contra! small
  have form := FermatSquarefreeRow7933.dyadic (j:=s) pp p2 (dvd_refl (2^s)) div
  have base : 16384∣p-1 := (show 2^14∣2^(s+1) from Nat.pow_dvd_pow 2 (by omega)).trans form
  obtain ⟨i,hi⟩ := base
  have p1 := pp.one_lt
  have ismall : i<1038 := by omega
  have pval : p=value i := by dsimp only [value]; omega
  have bound : s<24 := by
    by_contra! v
    have size := Nat.le_of_dvd (by omega : 0<p-1) form
    have pow := Nat.pow_le_pow_right (by decide : 0<2) (show 25 ≤ s+1 by omega)
    norm_num at pow
    omega
  have zero := (ZMod.natCast_eq_zero_iff (1+65537^(2^s)) p).mpr div
  push_cast at zero
  have neg : (65537:ZMod p)^(2^s) = -1 := by linear_combination zero
  have ne : (-1:ZMod p)≠1 := by
    intro same
    have v : (2:ZMod p)=0 := by linear_combination -same
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using v)
    have sz := Nat.le_of_dvd (by decide : 0<2) d
    omega
  have before : sqmod 65537 p 13≠1 := fun h=>ne (neg.symm.trans (late low ((one_iff p1).mp h)))
  have after : sqmod 65537 p 24=1 := (one_iff p1).mpr (late (s:=s+1) (by omega) (by
    rw [pow_succ (2:ℕ) s,pow_mul,neg]; norm_num))
  have actual := certificate i ismall (pval ▸ before) (pval ▸ after)
  rw [←pval] at actual
  have mx : p∣sqmod 65537 p s+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [correct,Nat.mod_add_mod]
    exact Nat.mod_eq_zero_of_dvd (by simpa only [add_comm] using div)
  have less : sqmod 65537 p s<p := by rw [correct]; exact Nat.mod_lt _ pp.pos
  have p_le := Nat.le_of_dvd (by omega : 0<sqmod 65537 p s+1) mx
  have matchVal : sqmod 65537 p s=p-1 := by omega
  have cert : ∀k:Fin 24,13 ≤ k.val → k.val≠15 → k.val≠17 →
      sqmod 65537 786433 k.val≠786433-1 ∧ sqmod 65537 3604481 k.val≠3604481-1 := by decide +kernel
  have ex := cert ⟨s,bound⟩ low not15 not17
  rcases actual with h|h
  · exact ex.1 (h ▸ matchVal)
  · exact ex.2 (h ▸ matchVal)
end FermatK4LayerFloor

/- In the remaining large-index 65537 branch the entire odd primitive
layer is squarefree. All its factors are at least seventeen million,
are one modulo twelve, and come only from the 65537 component. -/
namespace FermatK4PrimitiveRow
open Finset FermatOddSources FermatActualExterior

def primitive (s : ℕ) := (1+65537^(2^s))/2

theorem row {n y s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈({65537,y}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (small : 25000 ≤ y) (bound : y<17000000) (three : 3∣n) (five : 5∣n) (nineteen : 19∣n)
    (lo : 13 ≤ s) (ex15 : s≠15) (ex17 : s≠17)
    (phase : ∃m:ℕ,Odd m ∧ n.factorization 65537=2^s*m) :
    let T:=primitive s
    Odd T ∧ Squarefree T ∧
    (∀p∈T.primeFactors,17000000 ≤ p ∧ p%12=1 ∧ 3*2^(s+1)∣p-1 ∧
      p∈ordinary n {65537,y}) ∧
    (∀v∈n.primeFactors,v≠65537 → T.Coprime (shift n v)) := by
  let S : Finset ℕ := {65537,y}
  let T := primitive s
  have qm := (spec 65537).mp (by simp)
  have pf := Nat.mem_primeFactors.mpr ⟨qm.1,(dvd_pow_self 65537 (by decide : 2≠0)).trans qm.2.2,hn.2.ne'⟩
  have pow := (show (65537:ℕ)≡1 [MOD 4] by decide).pow (2^s)
  rw [one_pow] at pow
  change 65537^(2^s)%4=1%4 at pow
  have odd : Odd T := by apply Nat.odd_iff.mpr; dsimp only [T,primitive]; omega
  have stage : 1+65537^(2^s)=2*T := by dsimp only [T,primitive]; omega
  have td : T∣1+65537^(2^s) := stage ▸ dvd_mul_left _ _
  obtain ⟨m,om,em⟩ := phase
  have target : 1+65537^(2^s)∣shift n 65537 := by
    have d := om.nat_add_dvd_pow_add_pow (65537^(2^s)) 1
    simpa only [shift,em,pow_mul,one_pow,add_comm 1] using d
  have only := FermatK4LayerSplit.single hn spec small three five nineteen
  have parts (p : ℕ) (mp : p∈T.primeFactors) : 17000000 ≤ p ∧ p%12=1 ∧ 3*2^(s+1)∣p-1 ∧ p∈ordinary n S := by
    have pp := Nat.prime_of_mem_primeFactors mp
    have dp := Nat.dvd_of_mem_primeFactors mp
    have p2 : p≠2 := by rintro rfl; exact odd.not_two_dvd_nat dp
    have d := dp.trans td
    have g := FermatK4LayerFloor.floor pp p2 lo ex15 ex17 d
    have dy := FermatSquarefreeRow7933.dyadic pp p2 (dvd_refl (2^s)) d
    have four : 4∣p-1 := (show 2^2∣2^(s+1) from Nat.pow_dvd_pow 2 (by omega)).trans dy
    have dt := d.trans target
    have ny : p≠y := by omega
    have r2 : p%3≠2 := fun h=>ny (only p pp p2 h dt)
    have r0 : p%3≠0 := by
      intro zz
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero zz)
      omega
    have th : 3∣p-1 := by omega
    have out : p∉S := by simp [S,ny,show p≠65537 by omega]
    exact ⟨g,by omega,((by decide : Nat.Coprime 3 2).pow_right _).mul_dvd_of_dvd_of_dvd th dy,
      mem_filter.mpr ⟨member hn pf pp p2 dt,out⟩⟩
  have all : T.primeFactors⊆ordinary n S := fun _ mp=>(parts _ mp).2.2.2
  have x := td.trans target
  have tn : T≠0 := odd.pos.ne'
  have free : Squarefree T := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp sq
    have dp := (dvd_mul_right p p).trans sq
    have mP := all (Nat.mem_primeFactors.mpr ⟨pp,dp,tn⟩)
    have big := ((sq.trans x).trans (dvd_prod_of_mem (shift n) pf))
    rw [total hn,←pow_two] at big
    have p2 := (prime mP).2
    have cop := ((Nat.coprime_primes pp Nat.prime_two).mpr p2).pow_left 2
    exact (mem_filter.mp mP).2 ((spec p).mpr ⟨pp,p2,cop.dvd_of_dvd_mul_left big⟩)
  exact ⟨odd,free,parts,FermatRowExclusive7933.exclusive hn spec pf tn x all⟩
end FermatK4PrimitiveRow

/- Once the 65537-exponent is divisible by 2^21, every odd factor of
the entire component is an ordinary prime at least 113246209. -/
namespace FermatK4FullRow
open Finset FermatOddSources FermatActualExterior

private theorem small_rows : ∀k:Fin 27,let p:=1+4194304*k.val
    1<p → p<17000000 ∨ p%3=1 →
    ∃d∈({3,5,7,13,61,97,401,1187}:Finset ℕ),1<d ∧ d<p ∧ d∣p := by decide +kernel

theorem lower {p : ℕ} (pr : p.Prime) (form : 4194304∣p-1) (mode : p<17000000 ∨ p%3=1) :
    113246209 ≤ p := by
  by_contra! lo
  obtain ⟨k,hk⟩ := form
  have pos := pr.one_lt
  have ks : k<27 := by omega
  have eq : 1+4194304*k=p := by omega
  have test := small_rows ⟨k,ks⟩
  change 1<1+4194304*k → (1+4194304*k<17000000 ∨ (1+4194304*k)%3=1) → _ at test
  rw [eq] at test
  obtain ⟨d,_,hd,du,dv⟩ := test pos mode
  rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega

private theorem combine {p : ℕ} (gt : 1<p) (h : p%3=1) (d : 4∣p-1) :
    3∣p-1 ∧ p%12=1 := by omega

set_option maxHeartbeats 650000 in
theorem row {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈({65537,y}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (small : 25000 ≤ y) (bound : y<17000000) (three : 3∣n) (five : 5∣n) (nineteen : 19∣n)
    (ed : 2^21∣n.factorization 65537) :
    let T:=FermatSquarefreeRow7933.half n 65537
    Odd T ∧ Squarefree T ∧
    (∀p∈T.primeFactors,113246209 ≤ p ∧ p%12=1 ∧ 3*2^22∣p-1 ∧
      p∈ordinary n {65537,y}) ∧
    (∀v∈n.primeFactors,v≠65537 → T.Coprime (shift n v)) := by
  let S : Finset ℕ := {65537,y}
  let T := FermatSquarefreeRow7933.half n 65537
  have qm := (spec 65537).mp (by simp)
  have pf := Nat.mem_primeFactors.mpr ⟨qm.1,(dvd_pow_self 65537 (by decide : 2≠0)).trans qm.2.2,hn.2.ne'⟩
  have pow := (show (65537:ℕ)≡1 [MOD 4] by decide).pow (n.factorization 65537)
  rw [one_pow] at pow
  change 65537^(n.factorization 65537)%4=1%4 at pow
  have odd : Odd T := by
    apply Nat.odd_iff.mpr
    dsimp only [T,FermatSquarefreeRow7933.half,shift]
    omega
  have stage : shift n 65537=2*T := by dsimp only [T,FermatSquarefreeRow7933.half,shift]; omega
  have x : T∣shift n 65537 := stage ▸ dvd_mul_left _ _
  have only := FermatK4LayerSplit.single hn spec small three five nineteen
  have parts (p : ℕ) (mp : p∈T.primeFactors) : 113246209 ≤ p ∧ p%12=1 ∧ 3*2^22∣p-1 ∧ p∈ordinary n S := by
    have pp := Nat.prime_of_mem_primeFactors mp
    have dp := Nat.dvd_of_mem_primeFactors mp
    have p2 : p≠2 := by rintro rfl; exact odd.not_two_dvd_nat dp
    have dt := dp.trans x
    have dy := FermatSquarefreeRow7933.dyadic pp p2 ed dt
    have four : 4∣p-1 := (show 4∣2^(21+1) by decide).trans dy
    have r0 : p%3≠0 := by
      intro zz
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero zz)
      omega
    have one : p%3=1 ∨ p=y := by
      by_cases two : p%3=2
      · exact Or.inr (only p pp p2 two dt)
      · exact Or.inl (by omega)
    have mode : p<17000000 ∨ p%3=1 := by
      rcases one with h|h
      · exact Or.inr h
      · exact Or.inl (h.symm ▸ bound)
    have g := lower pp dy mode
    have ny : p≠y := by omega
    have m3 := one.resolve_right ny
    obtain ⟨th,r12⟩ := combine pp.one_lt m3 four
    have out : p∉S := by simp [S,ny,ne_of_gt ((by decide : 65537<113246209).trans_le g)]
    exact ⟨g,r12,((by decide : Nat.Coprime 3 2).pow_right _).mul_dvd_of_dvd_of_dvd th dy,
      mem_filter.mpr ⟨member hn pf pp p2 dt,out⟩⟩
  have all : T.primeFactors⊆ordinary n S := fun _ mp=>(parts _ mp).2.2.2
  have tn : T≠0 := odd.pos.ne'
  have free : Squarefree T := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp sq
    have dp := (dvd_mul_right p p).trans sq
    have mP := all (Nat.mem_primeFactors.mpr ⟨pp,dp,tn⟩)
    have big := ((sq.trans x).trans (dvd_prod_of_mem (shift n) pf))
    rw [total hn,←pow_two] at big
    have p2 := (prime mP).2
    have cop := ((Nat.coprime_primes pp Nat.prime_two).mpr p2).pow_left 2
    exact (mem_filter.mp mP).2 ((spec p).mpr ⟨pp,p2,cop.dvd_of_dvd_mul_left big⟩)
  exact ⟨odd,free,parts,FermatRowExclusive7933.exclusive hn spec pf tn x all⟩
end FermatK4FullRow

/- If the odd factors congruent to two modulo three in an even-power
shift have only one possible value p, that value is Wieferich to the
base. Removing a factor p from the exponent preserves an earlier
even shift, so this criterion also covers ramified exponent indices. -/
namespace FermatK4Wieferich
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

theorem square {X p : ℕ} (pp : p.Prime) (p2 : p≠2) (pr : p%3=2)
    (xr : X%3=2) (x4 : X%4=2) (dv : p∣X)
    (unique : ∀r:ℕ,r.Prime → r≠2 → r%3=2 → r∣X → r=p) : p^2∣X := by
  have td : 2∣X := by omega
  have cp := (Nat.coprime_primes Nat.prime_two pp).mpr p2.symm
  obtain ⟨w,hw⟩ := cp.mul_dvd_of_dvd_of_dvd td dv
  have vr : w%3=2 := by
    have modp : (2*p)%3=1 := by omega
    rw [hw,Nat.mul_mod,modp,one_mul,Nat.mod_mod] at xr
    exact xr
  obtain ⟨r,rp,dr,rr⟩ := exists_prime_mod3 w vr
  have r2 : r≠2 := by
    intro e
    obtain ⟨j,hj⟩ := e ▸ dr
    have d : 4∣X := ⟨p*j,by rw [hw,hj]; ring⟩
    omega
  have e := unique r rp r2 rr (hw ▸ dr.mul_left _)
  obtain ⟨q,hq⟩ := e ▸ dr
  exact ⟨2*q,by rw [hw,hq]; ring⟩

private theorem wieferich_from_square {b a p : ℕ} (pp : p.Prime) (gt : 2<p) (off : ¬p∣a)
    (base : ¬p∣b) (square : p^2 ∣ b^a+1) : b^(p-1) ≡ 1 [MOD p^2] := by
  let r := orderOf (b:ZMod (p^2))
  have zero := (ZMod.natCast_eq_zero_iff (b^a+1) (p^2)).mpr square
  push_cast at zero
  have neg : (b:ZMod (p^2))^a = -1 := eq_neg_of_add_eq_zero_left zero
  have twice : (b:ZMod (p^2))^(a*2)=1 := by rw [pow_mul,neg]; norm_num
  have rl : r∣a*2 := orderOf_dvd_of_pow_eq_one twice
  have no2 : ¬p∣2 := fun d=>(Nat.not_le.mpr gt) (Nat.le_of_dvd (by decide) d)
  have pcop := (pp.coprime_iff_not_dvd.mpr (fun dv=>(pp.dvd_mul.mp dv).elim off no2)).symm
  have cop : r.Coprime p := pcop.of_dvd_left rl
  have twop := (pp.coprime_iff_not_dvd.mpr base).symm
  have euler := Nat.ModEq.pow_totient (twop.pow_right 2)
  rw [Nat.totient_prime_pow_succ pp 1,pow_one] at euler
  have ep : (b:ZMod (p^2))^(p*(p-1))=1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr euler
  have next : r∣p-1 := cop.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one ep)
  obtain ⟨j,hj⟩ := next
  have final : (b:ZMod (p^2))^(p-1)=1 := by rw [hj,pow_mul,pow_orderOf_eq_one,one_pow]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using final)

theorem criterion {b p e : ℕ} (pp : p.Prime) (p2 : p≠2) (pr : p%3=2)
    (b3 : b%3=2) (b4 : b%4=1) (ep : 0<e) (ev : Even e) (d : p∣b^e+1)
    (unique : ∀r:ℕ,r.Prime → r≠2 → r%3=2 → r∣b^e+1 → r=p) :
    b^(p-1)≡1 [MOD p^2] := by
  let _ : Fact p.Prime := ⟨pp⟩
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases pe : p∣e
    · obtain ⟨k,hk⟩ := pe
      have kp : 0<k := by
        by_contra! no
        have ky : k=0 := by omega
        rw [ky,mul_zero] at hk
        omega
      have min := Nat.mul_le_mul_right k pp.two_le
      have less : k<e := by omega
      have keven : Even k := by
        rw [hk,Nat.even_mul] at ev
        exact ev.resolve_left (Nat.not_even_iff_odd.mpr (pp.odd_of_ne_two p2))
      have sub : b^k+1∣b^e+1 := by
        rw [hk,mul_comm p,pow_mul]
        simpa only [one_pow] using (pp.odd_of_ne_two p2).nat_add_dvd_pow_add_pow (b^k) 1
      have z := (ZMod.natCast_eq_zero_iff (b^e+1) p).mpr d
      rw [hk,mul_comm p,pow_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,ZMod.pow_card] at z
      have inside : p∣b^k+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa only [Nat.cast_add,Nat.cast_one] using z)
      exact ih k less kp keven inside (fun r rp r2 r3 dv=>unique r rp r2 r3 (dv.trans sub))
    · obtain ⟨m,hm⟩ := ev
      have step := ((show b≡2 [MOD 3] from b3).pow 2).trans (show (2:ℕ)^2≡1 [MOD 3] by decide)
      have mod3 := step.pow m
      rw [one_pow,←pow_mul,show 2*m=e by omega] at mod3
      have mod4 := (show b≡1 [MOD 4] from b4).pow e
      rw [one_pow] at mod4
      change b^e%3=1%3 at mod3
      change b^e%4=1%4 at mod4
      have sq := square pp p2 pr (by omega : (b^e+1)%3=2) (by omega : (b^e+1)%4=2) d unique
      have off : ¬p∣b := by
        intro db
        have dv := db.trans (dvd_pow_self b ep.ne')
        exact pp.not_dvd_one ((Nat.dvd_add_right dv).mp d)
      exact wieferich_from_square pp (by have := pp.two_le; omega) pe off sq

end FermatK4Wieferich

/- The sole possible residue-two recipient in the high 65537 branch
would have to be Wieferich. A bounded modular check eliminates all such
recipients below the known partner limit of 8.5 million. -/
namespace FermatK4NoMinority
open FermatOddSources FermatK4LayerSplit
private def value (i : ℕ) := 1+16384*i
private def test (i : ℕ) : ℕ :=
  let p:=value i
  (sqmod 65537 (p^2) 14)^i%(p^2)
private def Check (b : ℕ) : Prop := ∀j:Fin 16,let i:=16*b+j.val
  i<519 → (value i)%3=2 → test i≠1
private instance (b : ℕ) : Decidable (Check b) := by unfold Check; infer_instance
private theorem row0 : Check 0 := by decide +kernel
private theorem row1 : Check 1 := by decide +kernel
private theorem row2 : Check 2 := by decide +kernel
private theorem row3 : Check 3 := by decide +kernel
private theorem row4 : Check 4 := by decide +kernel
private theorem row5 : Check 5 := by decide +kernel
private theorem row6 : Check 6 := by decide +kernel
private theorem row7 : Check 7 := by decide +kernel
private theorem row8 : Check 8 := by decide +kernel
private theorem row9 : Check 9 := by decide +kernel
private theorem row10 : Check 10 := by decide +kernel
private theorem row11 : Check 11 := by decide +kernel
private theorem row12 : Check 12 := by decide +kernel
private theorem row13 : Check 13 := by decide +kernel
private theorem row14 : Check 14 := by decide +kernel
private theorem row15 : Check 15 := by decide +kernel
private theorem row16 : Check 16 := by decide +kernel
private theorem row17 : Check 17 := by decide +kernel
private theorem row18 : Check 18 := by decide +kernel
private theorem row19 : Check 19 := by decide +kernel
private theorem row20 : Check 20 := by decide +kernel
private theorem row21 : Check 21 := by decide +kernel
private theorem row22 : Check 22 := by decide +kernel
private theorem row23 : Check 23 := by decide +kernel
private theorem row24 : Check 24 := by decide +kernel
private theorem row25 : Check 25 := by decide +kernel
private theorem row26 : Check 26 := by decide +kernel
private theorem row27 : Check 27 := by decide +kernel
private theorem row28 : Check 28 := by decide +kernel
private theorem row29 : Check 29 := by decide +kernel
private theorem row30 : Check 30 := by decide +kernel
private theorem row31 : Check 31 := by decide +kernel
private theorem row32 : Check 32 := by decide +kernel

private theorem finite_test (i : ℕ) (hi : i<519) (r : (value i)%3=2) : test i≠1 := by
  have table (k : Fin 33) : Check k.val := by
    fin_cases k
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
    · exact row16
    · exact row17
    · exact row18
    · exact row19
    · exact row20
    · exact row21
    · exact row22
    · exact row23
    · exact row24
    · exact row25
    · exact row26
    · exact row27
    · exact row28
    · exact row29
    · exact row30
    · exact row31
    · exact row32
  let k : Fin 33 := ⟨i/16,by omega⟩
  let j : Fin 16 := ⟨i%16,Nat.mod_lt _ (by decide)⟩
  have eq : 16*k.val+j.val=i := by dsimp [k,j]; omega
  have test' := table k j
  dsimp only at test'
  rw [eq] at test'
  exact test' hi r

theorem obstruction {p : ℕ} (lower : 1<p) (bound : p<8500000) (res : p%3=2) (index : 16384∣p-1) :
    ¬65537^(p-1)≡1 [MOD p^2] := by
  obtain ⟨i,hi⟩ := index
  have eq : value i=p := by unfold value; omega
  have cap : i<519 := by omega
  have h := finite_test i cap (eq.symm ▸ res)
  intro wie
  apply h
  unfold test
  rw [eq]
  change sqmod 65537 (p^2) 14 ^ i % p^2 = 1
  rw [correct,←Nat.pow_mod,←pow_mul]
  change 65537^(16384*i)%p^2=1
  rw [←hi]
  have sq : 1<p^2 := by nlinarith
  change 65537^(p-1)%p^2=1%p^2 at wie
  simpa only [Nat.mod_eq_of_lt sq] using wie

theorem no_minor {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈({65537,y}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (small : 25000 ≤ y) (bound : y%3=2 → y<8500000)
    (three : 3∣n) (five : 5∣n) (nineteen : 19∣n)
    (ed : 2^13∣n.factorization 65537) :
    ∀p:ℕ,p.Prime → p≠2 → p∣shift n 65537 → p%3≠2 := by
  have only := single hn spec small three five nineteen
  have zm := (spec 65537).mp (by simp)
  have ge := (zm.1.pow_dvd_iff_le_factorization hn.2.ne').mp zm.2.2
  have even := even_iff_two_dvd.mpr ((by decide : 2∣2^13).trans ed)
  intro p pp p2 d res
  have py := only p pp p2 res d
  have h := FermatK4Wieferich.criterion (b:=65537) (e:=n.factorization 65537)
    pp p2 res (by decide) (by decide) (by omega) even (by simpa only [shift,add_comm] using d)
    (fun r rp r2 r3 dr=>(only r rp r2 r3 (by simpa only [shift,add_comm] using dr)).trans py.symm)
  have ind := FermatSquarefreeRow7933.dyadic pp p2 ed d
  exact obstruction pp.one_lt (py.symm ▸ bound (py ▸ res)) res ind h
end FermatK4NoMinority

/- The remaining dyadic levels above sixteen begin at nineteen.
Three smaller prime candidates have odd order after 19 squarings,
so no further factor of an arbitrary odd exponent can make them divide
the 65537 shift. -/
namespace FermatK4LateFloor
open Finset FermatOddSources FermatK4LayerSplit

private def factors : Finset ℕ := {5,7,11,13,17,19,23,29,31,37,41,43,61,71,173,347,359,401,727,1033,1187,2699}
private def bases : Finset ℕ := {27,33,39}
private theorem rows : ∀k:Fin 108,let p:=1+1048576*k.val
    1<p → p%3=1 →
    (∃d∈factors,1<d ∧ d<p ∧ d∣p) ∨ (∃u∈bases,sqmod 65537 p 19^u%p=1) := by decide +kernel

private theorem odd_root {p b e u : ℕ} (pp : p.Prime) (p2 : p≠2)
    (ou : Odd u) (ed : 2^19∣e) (dv : p∣1+b^e)
    (test : sqmod b p 19^u%p=1) : False := by
  have pos := pp.one_lt
  rw [correct,←Nat.pow_mod] at test
  have eq : (((b:ZMod p)^(2^19))^u)=1 := by
    have h := (ZMod.natCast_eq_natCast_iff' ((b^(2^19))^u) 1 p).mpr
      (by simpa only [Nat.mod_eq_of_lt pos] using test)
    simpa only [Nat.cast_pow,Nat.cast_one] using h
  obtain ⟨m,hm⟩ := ed
  have zero := (ZMod.natCast_eq_zero_iff (1+b^e) p).mpr dv
  push_cast at zero
  have neg : (b:ZMod p)^e= -1 := by linear_combination zero
  have one : ((b:ZMod p)^e)^u=1 := by
    rw [hm,pow_mul,←pow_mul,mul_comm m u,pow_mul,eq,one_pow]
  rw [neg,ou.neg_one_pow] at one
  have vanish : (2:ZMod p)=0 := by linear_combination -one
  have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using vanish)
  have small := Nat.le_of_dvd (by decide : 0<2) d
  omega

private theorem proper_factor {p d:ℕ} (pp:p.Prime) (lo:1<d) (hi:d<p) (dv:d∣p) : False := by
  rcases (Nat.dvd_prime pp).mp dv with h|h <;> omega

set_option maxHeartbeats 700000 in
theorem floor {n y p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈({65537,y}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (small : 25000 ≤ y) (bound : y%3=2 → y<8500000)
    (three : 3∣n) (five : 5∣n) (nineteen : 19∣n)
    (ed : 2^19∣n.factorization 65537) (pp : p.Prime) (p2 : p≠2) (dv : p∣shift n 65537) :
    113246209 ≤ p := by
  have ge := pp.one_lt
  have dy := FermatSquarefreeRow7933.dyadic pp p2 ed dv
  change 1048576∣p-1 at dy
  have res := FermatK4NoMinority.no_minor hn spec small bound three five nineteen
    ((Nat.pow_dvd_pow 2 (by decide : 13 ≤ 19)).trans ed) p pp p2 dv
  have r3 : p%3=1 := by
    by_contra no
    have dr : 3∣p := by omega
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp dr
    rw [←e] at dy
    exact (by decide : ¬1048576∣3-1) dy
  obtain ⟨k,hk⟩ := dy
  by_contra! cap
  have ks : k<108 := by omega
  have eq : 1+1048576*k=p := by omega
  have h := rows ⟨k,ks⟩
  dsimp only at h
  rw [eq] at h
  rcases h ge r3 with ⟨d,_,hd,du,dv⟩|⟨u,mu,test⟩
  · exact proper_factor pp hd du dv
  · exact odd_root (b:=65537) (e:=n.factorization 65537) pp p2 ((by decide : ∀u∈bases,Odd u) u mu) ed dv test
end FermatK4LateFloor

/- The small ordinary sources of 65537 and of its only possible small
ordinary predecessor form a short chain. The supplier candidates in the
65537 branch already occur in the finite forest lists of the adjacent
upstream reductions. This result classifies each edge separately. -/
namespace FermatK4Sources
open Finset FermatBand7933 FermatActualExterior

def targets : Finset ℕ := {65537,262147,116917561}
def leftover : Finset ℕ := {1,223,7933}
def smallfactors : Finset ℕ := {3,5,7,11,13,17,19,37,47,53,79,839,2017,3079}
def Matches (t p : ℕ) : Prop := (t=65537 ∧ p=262147) ∨ (t=262147 ∧ p=116917561)
private instance (t p : ℕ) : Decidable (Matches t p) := by unfold Matches; infer_instance

private theorem cofactor {v : ℕ} (pos : 0<v) (low : v<8192)
    (factors : ∀r:ℕ,r.Prime → r∣v → r=223 ∨ r=7933) : v∈leftover := by
  by_cases eq : v=1
  · simp [leftover,eq]
  let f := v.minFac
  have df : f∣v := Nat.minFac_dvd v
  have ff := factors f (Nat.minFac_prime eq) df
  have fl : 223 ≤ f := by rcases ff with h|h <;> omega
  obtain ⟨u,hu⟩ := df
  have small : u<223 := by
    have le := Nat.mul_le_mul_right u fl
    omega
  have one : u=1 := by
    by_contra no
    have ur := Nat.minFac_dvd u
    have uv : u∣v := hu ▸ dvd_mul_left u _
    have choices := factors u.minFac (Nat.minFac_prime no) (ur.trans uv)
    have up : 0<u := by
      by_contra! bad
      have zero : u=0 := by omega
      rw [zero,mul_zero] at hu
      omega
    have ul := Nat.le_of_dvd up ur
    rcases choices with h|h <;> omega
  rw [one,mul_one] at hu
  simp only [leftover,mem_insert,mem_singleton]
  rw [hu]
  exact Or.inr ff

private theorem table : ∀t∈targets,∀j:Fin 13,∀v∈leftover,
    let p:=2*t*(2^j.val*v)-1
    p<1073758207 → Matches t p ∨ ∃r∈smallfactors,1<r ∧ r<p ∧ r∣p := by decide +kernel

private theorem core_facts {r : ℕ} (mr : r∈core) : r.Prime ∧ r≠2 ∧ r≤19423 := by
  simp only [core,mem_insert,mem_singleton] at mr
  rcases mr with h|h|h|h|h|h|h|h|h|h <;> subst r <;> norm_num

set_option maxHeartbeats 800000 in
theorem classify {n p t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀r:ℕ,r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (large : ∀r∈S,25000 ≤ r)
    (known : ∀r∈core,r∣n)
    (gap : ∀r:ℕ,r.Prime → r≠2 → r∣n → ¬r^2∣n → r<49468 → r∈core)
    (pm : p∈ordinary n S) (mt : t∈targets) (target : t∣p+1) : Matches t p ∨ 1073758207 ≤ p := by
  by_cases high : 1073758207 ≤ p
  · exact Or.inr high
  left
  obtain ⟨pp,p2⟩ := prime pm
  have tOdd := (by decide : ∀t∈targets,Nat.Coprime 2 t) t mt
  have minT := (by decide : ∀t∈targets,65537 ≤ t) t mt
  have be := tOdd.mul_dvd_of_dvd_of_dvd ((pp.odd_of_ne_two p2).add_one.two_dvd) target
  obtain ⟨u,hu⟩ := be
  have up : 0<u := by
    by_contra! bad
    have zero : u=0 := by omega
    rw [zero,mul_zero] at hu
    omega
  have mul := Nat.mul_le_mul_right u (show 131074 ≤ 2*t by omega)
  have us : u<8192 := by omega
  have minP := (Nat.le_of_dvd (by omega : 0<p+1) target)
  have pf : p∈n.primeFactors := mem_of_mem_erase (mem_filter.mp pm).1
  have one (r : ℕ) (m : r∈ordinary n S) : n.factorization r=1 := by
    obtain ⟨rp,r2⟩ := prime m
    have dv := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp m).1)
    have pos := rp.factorization_pos_of_dvd hn.2.ne' dv
    by_contra! ne
    exact (mem_filter.mp m).2 ((spec r).mpr ⟨rp,r2,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have shift (r : ℕ) (m : r∈ordinary n S) : FermatOddSources.shift n r=r+1 := by
    simp only [FermatOddSources.shift,one r m,pow_one,add_comm]
  have base : core⊆ordinary n S := by
    intro r mr
    have facts := core_facts mr
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨facts.2.1,Nat.mem_primeFactors.mpr ⟨facts.1,known r mr,hn.2.ne'⟩⟩,
      fun h=>by have := large r h; omega⟩
  have oddfactor (r : ℕ) (rp : r.Prime) (r2 : r≠2) (rd : r∣u) : r=223 ∨ r=7933 := by
    have rs := (Nat.le_of_dvd up rd).trans_lt us
    have dr : r∣p+1 := hu ▸ rd.mul_left (2*t)
    have rr := FermatOddSources.member hn pf rp r2 (by simpa only [shift p pm] using dr)
    have dn := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase rr)
    have no : r∉S := by intro mr; have ge := large r mr; omega
    have nonsq : ¬r^2∣n := fun sq=>no ((spec r).mpr ⟨rp,r2,sq⟩)
    have mc := gap r rp r2 dn nonsq (by omega)
    have free : r∉blocked := by
      intro used
      have occupied : ∀s∈blocked,∃v∈core,s∣v+1 := by decide +kernel
      obtain ⟨v,mv,dv⟩ := occupied r used
      have vm := base mv
      have same := FermatOddSources.unique hn rp r2 (one r (base mc)) pf
        (mem_of_mem_erase (mem_filter.mp vm).1) (by simpa only [shift p pm] using dr)
        (by simpa only [shift v vm] using dv)
      have low := (by decide : ∀s∈core,s≤19423) v mv
      omega
    exact (by decide : ∀s∈core,s∉blocked → s<8192 → s=223 ∨ s=7933) r mc free rs
  let k := u.factorization 2
  let v := u/2^k
  have id : 2^k*v=u := Nat.ordProj_mul_ordCompl_eq_self u 2
  have vp : 0<v := Nat.ordCompl_pos 2 up.ne'
  have vu : v∣u := Nat.ordCompl_dvd u 2
  have no2 : ¬2∣v := Nat.not_dvd_ordCompl Nat.prime_two up.ne'
  have two := cofactor vp ((Nat.le_of_dvd up vu).trans_lt us)
    (fun r pr dv=>oddfactor r pr (by rintro rfl; exact no2 dv) (dv.trans vu))
  have kl : k<13 := by
    by_contra! bad
    have t := (Nat.pow_le_pow_right (by decide : 0<2) bad).trans (Nat.le_mul_of_pos_right (2^k) vp)
    rw [id] at t
    norm_num at t
    omega
  have h := table t mt ⟨k,kl⟩ v two
  change 2*t*(2^k*v)-1<1073758207 → Matches t (2*t*(2^k*v)-1) ∨
    ∃r∈smallfactors,1<r ∧ r<2*t*(2^k*v)-1 ∧ r∣2*t*(2^k*v)-1 at h
  rw [id,←hu,Nat.add_sub_cancel] at h
  rcases h (by omega) with matchP|⟨r,_,_,_,dv⟩
  · exact matchP
  · rcases (Nat.dvd_prime pp).mp dv with e|e <;> omega

theorem first {p : ℕ} (h : Matches 65537 p ∨ 1073758207 ≤ p) : p=262147 ∨ 1073758207 ≤ p := by
  simpa [Matches] using h

theorem second {p : ℕ} (h : Matches 262147 p ∨ 1073758207 ≤ p) : p=116917561 ∨ 1073758207 ≤ p := by
  simpa [Matches] using h

theorem third {p : ℕ} (h : Matches 116917561 p ∨ 1073758207 ≤ p) : 1073758207 ≤ p := by
  simpa [Matches] using h

end FermatK4Sources

/- Trace the forced small ordinary sources of 65537 until reaching
either an ordinary prime above one billion or the other repeated prime.
The latter source has valuation four modulo eight. -/
namespace FermatK4SourceChain
open Finset FermatActualExterior FermatOddSources FermatK4Sources FermatBand7933

private theorem source {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (mq : q∈n.primeFactors) :
    ∃p∈n.primeFactors,q∣shift n p := by
  have qp := Nat.prime_of_mem_primeFactors mq
  have dv : q∣∏r∈n.primeFactors,shift n r := by
    rw [total hn]
    exact (Nat.dvd_of_mem_primeFactors mq).mul_left _
  exact (Prime.dvd_finsetProd_iff qp.prime _).mp dv

theorem chain {n y : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀r:ℕ,r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (pair : S={65537,y}) (large : ∀r∈S,25000 ≤ r)
    (known : ∀r∈core,r∣n) (gap : ∀r:ℕ,r.Prime → r≠2 → r∣n → ¬r^2∣n → r<49468 → r∈core)
    (a : 8∣n.factorization 2) (e : 8∣n.factorization 65537) (f : 4∣n.factorization y)
    (sup : ∃p∈ordinary n S,65537∣p+1) :
    (∃p∈ordinary n S,1073758207 ≤ p ∧ ∃t∈targets,t∣p+1) ∨
      (262147∈ordinary n S ∧ 116917561∈ordinary n S ∧ 116917561∣shift n y ∧ n.factorization y%8=4) := by
  classical
  by_cases found : ∃p∈ordinary n S,1073758207 ≤ p ∧ ∃t∈targets,t∣p+1
  · exact Or.inl found
  right
  have uniqueSmall {p t : ℕ} (pm : p∈ordinary n S) (mt : t∈targets) (dt : t∣p+1) : Matches t p :=
    (classify hn spec large known gap pm mt dt).resolve_right (fun h=>found ⟨p,pm,h,t,mt,dt⟩)
  have pf {p : ℕ} (mp : p∈ordinary n S) := mem_of_mem_erase (mem_filter.mp mp).1
  have one {p : ℕ} (mp : p∈ordinary n S) : n.factorization p=1 := by
    obtain ⟨pr,pt⟩ := prime mp
    have ep := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (pf mp))
    by_contra! ne
    exact (mem_filter.mp mp).2 ((spec p).mpr ⟨pr,pt,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have simple {p t : ℕ} (mp : p∈ordinary n S) (d : t∣shift n p) : t∣p+1 := by
    simpa only [shift,one mp,pow_one,add_comm] using d
  have split {p : ℕ} (mp : p∈n.primeFactors) : p=2 ∨ p=65537 ∨ p=y ∨ p∈ordinary n S := by
    by_cases same : p=2
    · exact Or.inl same
    by_cases ms : p∈S
    · rw [pair,mem_insert,mem_singleton] at ms
      exact ms.elim (fun h=>Or.inr (Or.inl h)) (fun h=>Or.inr (Or.inr (Or.inl h)))
    exact Or.inr (Or.inr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨same,mp⟩,ms⟩)))
  obtain ⟨p,mp,dp⟩ := sup
  have hp : p=262147 := by simpa [Matches] using uniqueSmall mp (by decide : 65537∈targets) dp
  have m1 : 262147∈ordinary n S := hp ▸ mp
  obtain ⟨q,mq,dq⟩ := source hn (pf m1)
  have r1 := (prime m1).1
  have oddSource {b : ℕ} (d : 262147∣shift n b) (dv : 2∣n.factorization b) : False := by
    have h := FermatSquarefreeRow7933.dyadic (j:=1) r1 (by decide) dv d
    exact (by decide : ¬4∣262147-1) h
  have oq : q∈ordinary n S := by
    rcases split mq with h|h|h|h
    · subst q; exact False.elim (oddSource dq ((by decide : 2∣8).trans a))
    · subst q; exact False.elim (oddSource dq ((by decide : 2∣8).trans e))
    · subst q; exact False.elim (oddSource dq ((by decide : 2∣4).trans f))
    · exact h
  have hq : q=116917561 := by simpa [Matches] using uniqueSmall oq (by decide : 262147∈targets) (simple oq dq)
  have m2 : 116917561∈ordinary n S := hq ▸ oq
  have r2 := (prime m2).1
  obtain ⟨v,mv,ds⟩ := source hn (pf m2)
  have ban {b : ℕ} (d : 116917561∣shift n b) (eight : 8∣n.factorization b) : False := by
    have h := FermatSquarefreeRow7933.dyadic (j:=3) r2 (by decide) eight d
    exact (by decide : ¬16∣116917561-1) h
  have vy : v=y := by
    rcases split mv with h|h|h|h
    · subst v; exact False.elim (ban ds a)
    · subst v; exact False.elim (ban ds e)
    · exact h
    · have no := uniqueSmall h (by decide : 116917561∈targets) (simple h ds)
      simp [Matches] at no
  have edge : 116917561∣shift n y := vy ▸ ds
  have no : ¬8∣n.factorization y := fun h=>ban edge h
  have m4 : n.factorization y%4=0 := Nat.mod_eq_zero_of_dvd f
  have m8 : n.factorization y%8≠0 := fun h=>no (Nat.dvd_of_mod_eq_zero h)
  exact ⟨m1,m2,edge,by omega⟩

end FermatK4SourceChain

/- The first 65537-adic Fermat contribution is exactly one. If the
odd index were divisible by 65537, the generic prime-index witness
would require a second repeated residue-two prime in a four-element
arithmetic progression with no primes. The prime-index construction
originates with @AlfredMelson and its exact order with F64FixedDepth. -/
namespace FermatK4BinaryVal
open Finset FermatOddSources

private theorem window {p : ℕ} (pp : p.Prime) (pos : 1<p) (limit : p<8500000)
    (d : 2097184∣p-1) : False := by
  obtain ⟨k,hk⟩ := d
  have ks : k<5 := by omega
  have eq : 1+2097184*k=p := by omega
  have table : ∀k:Fin 5,let p:=1+2097184*k.val
      1<p → ∃r∈({3,5,7,487}:Finset ℕ),1<r ∧ r<p ∧ r∣p := by decide +kernel
  have row := table ⟨k,ks⟩
  dsimp only at row
  rw [eq] at row
  obtain ⟨r,_,_,_,dv⟩ := row pos
  rcases (Nat.dvd_prime pp).mp dv with h|h <;> omega

theorem valuation {n y m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈({65537,y}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (small : 25000 ≤ y) (bound : y%3=2 → y<8500000) (three : 3∣n) (five : 5∣n)
    (em : n.factorization 2=16*m) (om : Odd m) :
    ¬65537∣m ∧ (2^n.factorization 2+1).factorization 65537=1 := by
  have primeF := ((spec 65537).mp (by simp)).1
  let _ : Fact (Nat.Prime 65537) := ⟨primeF⟩
  have ep := om.pos
  have d2 := Nat.dvd_of_factorization_pos (show n.factorization 2≠0 by omega)
  have pf {p : ℕ} (pr : p.Prime) (dv : p∣n) := Nat.mem_primeFactors.mpr ⟨pr,dv,hn.2.ne'⟩
  have simple {p : ℕ} (pp : p.Prime) (p2 : p≠2) (d : p∣n) (z : p≠65537) (notY : p≠y) :
      n.factorization p=1 := by
    have h := pp.factorization_pos_of_dvd hn.2.ne' d
    by_contra! ne
    have v := (spec p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    simp only [mem_insert,mem_singleton,z,notY,or_self] at v
  have threeOne := simple Nat.prime_three (by decide) three (by decide) (by omega)
  have fiveOne := simple (by decide : Nat.Prime 5) (by decide) five (by decide) (by omega)
  have ds : 3∣shift n 5 := by rw [shift,fiveOne,pow_one]; decide
  have Eq : 2^n.factorization 2=65536^m := by rw [em,pow_mul]; rfl
  have no : ¬65537∣m := by
    intro hit
    obtain ⟨p,pp,pr,notF,seed,_,idx⟩ := F64FixedDepth.layer_order (b:=65536) om primeF
      (by decide) (by decide) (by decide : 65537∣65536+1) (by decide) hit
    have gt := pp.one_lt
    have lo := Nat.le_of_dvd (show 0<p-1 by omega) idx
    have step : p∣shift n 2 := by simpa only [shift,Eq,add_comm 1] using seed
    have mem := mem_of_mem_erase (member hn (pf Nat.prime_two d2) pp (by omega) step)
    have py : p=y := by
      by_contra ne
      have pe := simple pp (by omega) (Nat.dvd_of_mem_primeFactors mem) notF ne
      have dr : 3∣shift n p := by rw [shift,pe,pow_one]; omega
      have same := unique hn Nat.prime_three (by decide) threeOne mem (pf (by decide) five) dr ds
      omega
    have expo : 2^4∣n.factorization 2 := by rw [em]; exact dvd_mul_right _ _
    have dy := FermatSquarefreeRow7933.dyadic pp (by omega) expo step
    have both := (by decide : Nat.Coprime 32 65537).mul_dvd_of_dvd_of_dvd dy idx
    exact window pp gt (py.symm ▸ bound (py ▸ pr)) both
  refine ⟨no,?_⟩
  have lte := padicValNat.pow_add_pow (x:=65536) (y:=1) (by decide : Odd 65537)
    (by decide : 65537∣65536+1) (by decide : ¬65537∣65536) (n:=m) om
  have zm : padicValNat 65537 m=0 := by
    rw [←Nat.factorization_def _ primeF]
    exact Nat.factorization_eq_zero_of_not_dvd no
  rw [one_pow,zm,add_zero,show (65536:ℕ)+1=65537 by decide,padicValNat.self primeF.one_lt] at lte
  rw [Eq,Nat.factorization_def _ primeF]
  exact lte

end FermatK4BinaryVal

/- The binary valuation one forces an ordinary source of 65537 to odd
order. Its only small branch passes through 262147 and 116917561 and
then reaches the other repeated prime to exponent four modulo eight. -/
namespace FermatK4BinaryChain
open Finset FermatOddSources FermatBand7933 FermatActualExterior FermatK4Sources

theorem actual {n y m : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀r:ℕ,r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (pair : S={65537,y}) (small : 25000 ≤ y)
    (bound : y%3=2 → y<8500000) (known : ∀r∈core,r∣n)
    (gap : ∀r:ℕ,r.Prime → r≠2 → r∣n → ¬r^2∣n → r<49468 → r∈core)
    (em : n.factorization 2=16*m) (om : Odd m)
    (ez : 8∣n.factorization 65537) (ey : 4∣n.factorization y) :
    ¬65537∣m ∧ (2^n.factorization 2+1).factorization 65537=1 ∧
    (∃p∈ordinary n S,Odd ((p+1).factorization 65537) ∧ (p=262147 ∨ 1073758207 ≤ p)) ∧
    ((∃p∈ordinary n S,1073758207 ≤ p ∧ ∃t∈targets,t∣p+1) ∨
      (262147∈ordinary n S ∧ 116917561∈ordinary n S ∧ 116917561∣shift n y ∧ n.factorization y%8=4)) := by
  obtain ⟨notIdx,bin⟩ := FermatK4BinaryVal.valuation hn (pair ▸ spec) small bound (known 3 (by decide))
    (known 5 (by decide)) em om
  have mp := om.pos
  have two := Nat.dvd_of_factorization_pos (show n.factorization 2≠0 by omega)
  have ea : 8∣n.factorization 2 := em ▸ ((by decide : 8∣16).trans (dvd_mul_right _ _))
  have evy := even_iff_two_dvd.mpr ((by decide : 2∣4).trans ey)
  have evz := even_iff_two_dvd.mpr ((by decide : 2∣8).trans ez)
  have all (r : ℕ) (mr : r∈S) : 25000 ≤ r := by
    rw [pair,mem_insert,mem_singleton] at mr
    rcases mr with h|h <;> omega
  obtain ⟨base,gap',regular⟩ := FermatTwoEven7933.ordinary_data hn spec all known gap
  have oddroot : Odd ((2^padicValNat 2 n+1).factorization 65537) := by
    rw [←Nat.factorization_def _ Nat.prime_two,bin]
    decide
  have sw : S={y,65537} := pair.trans (Finset.pair_comm _ _)
  obtain ⟨p,pm,_,od,_⟩ := FermatOrdinaryCarrier7933.donor hn two spec sw small (by decide)
    evy evz (by decide) oddroot base regular gap'
  have dp := Nat.dvd_of_factorization_pos od.pos.ne'
  have listed := FermatK4Sources.first (classify hn spec all known gap pm (by decide : 65537∈targets) dp)
  exact ⟨notIdx,bin,⟨p,pm,od,listed⟩,
    FermatK4SourceChain.chain hn spec pair all known gap ea ez ey ⟨p,pm,dp⟩⟩
end FermatK4BinaryChain

/- A terminal source whose exponent is divisible by four is a
quadratic nonresidue at a target whose predecessor has 2-adic
valuation three. -/
namespace FermatK4TerminalResidue

theorem nonresidue {p y e : ℕ} (pr : p.Prime) (form : p%16=9) (four : 4∣e)
    (hit : p∣1+y^e) : ∀c:ℕ,¬c^2≡y [MOD p] := by
  intro c rem
  have same := (rem.pow e).add_left 1
  rw [←pow_mul] at same
  change (1+c^(2*e))%p=(1+y^e)%p at same
  have source : p∣1+c^(2*e) := by
    apply Nat.dvd_of_mod_eq_zero
    exact same.trans (Nat.mod_eq_zero_of_dvd hit)
  have cap : 8∣2*e := by obtain ⟨k,hk⟩ := four; exact ⟨k,by rw [hk]; ring⟩
  have no2 : p≠2 := by omega
  have order := FermatSquarefreeRow7933.dyadic (j:=3) pr no2 cap source
  change 16∣p-1 at order
  omega
end FermatK4TerminalResidue
