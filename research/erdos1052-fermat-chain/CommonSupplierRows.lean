import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1

/-! Ordinary prime suppliers for a unitary perfect number with exactly
two repeated odd primes. The incoming valuation from one repeat to
the residue-two repeat is even. An odd contribution from the binary
source to a repeat of even valuation therefore needs an ordinary odd
supplier. Its size is at least four times the target prime minus one.
The proofs use the merged source budget and single-occurrence arguments. -/

namespace FermatOddSources
open Finset
def shift (n u : ℕ) := 1+u^n.factorization u

theorem total {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏u∈n.primeFactors,shift n u)=2*n :=
  (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.2.ne').symm.trans
    (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).2

theorem member {n u t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (mu:u∈n.primeFactors)
    (tp:t.Prime) (nt:t≠2) (dt:t∣shift n u) : t∈n.primeFactors.erase 2 := by
  have h := dt.trans (dvd_prod_of_mem (shift n) mu)
  rw [total hn] at h
  exact mem_erase.mpr ⟨nt,Nat.mem_primeFactors.mpr ⟨tp,(tp.dvd_mul.mp h).resolve_left
    (fun d => nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp d)),hn.2.ne'⟩⟩

theorem unique {n t u v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (tp:t.Prime) (nt:t≠2)
    (one:n.factorization t=1) (mu:u∈n.primeFactors) (mv:v∈n.primeFactors)
    (du:t∣shift n u) (dv:t∣shift n v) : u=v := by
  by_contra ne
  have sub : ({u,v}:Finset ℕ)⊆n.primeFactors := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl <;> assumption
  have h := prod_dvd_prod_of_subset _ _ (shift n) sub
  rw [prod_pair ne,total hn] at h
  have dt : t^2∣2*n := by rw [pow_two]; exact (mul_dvd_mul du dv).trans h
  have dn := (((Nat.coprime_primes tp Nat.prime_two).mpr nt).pow_left 2).dvd_of_dvd_mul_left dt
  have large := (tp.pow_dvd_iff_le_factorization hn.2.ne').mp dn
  omega

end FermatOddSources

namespace FermatActualExterior
open Finset
def ordinary (n : ℕ) (S : Finset ℕ) := (n.primeFactors.erase 2).filter (fun p=>p∉S)
theorem prime {n : ℕ} {S : Finset ℕ} {p : ℕ} (mem : p∈ordinary n S) : p.Prime ∧ p≠2 :=
  ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp mem).1),ne_of_mem_erase (mem_filter.mp mem).1⟩

end FermatActualExterior

namespace FermatBand7933
def core : Finset ℕ := {3,5,7,19,31,223,607,3967,7933,19423}
def blocked : Finset ℕ := {3,5,7,19,31,607,3967}
end FermatBand7933

namespace FermatTwoEven7933
open Finset FermatBand7933 FermatActualExterior
private theorem core_data (p : ℕ) (mp : p∈core) : p.Prime ∧ p≠2 ∧ p≤19423 := by
  simp only [core,mem_insert,mem_singleton] at mp
  rcases mp with h|h|h|h|h|h|h|h|h|h <;> subst p <;> norm_num

theorem ordinary_data {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (large : ∀p∈S,25000≤p)
    (known : ∀r∈core,r∣n)
    (gap : ∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) :
    core⊆ordinary n S ∧ (∀p∈ordinary n S,p<49468 → p∈core) ∧
    (∀p∈ordinary n S,49468≤p → p%3=1) := by
  have base : core⊆ordinary n S := by
    intro r mr
    obtain ⟨pr,r2,lo⟩ := core_data r mr
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨r2,Nat.mem_primeFactors.mpr ⟨pr,known r mr,hn.2.ne'⟩⟩,
      fun mem=>by have := large r mem; omega⟩
  have d {p : ℕ} (mp : p∈ordinary n S) : p∣n :=
    Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp mp).1)
  have e1 {p : ℕ} (mp : p∈ordinary n S) : n.factorization p=1 := by
    have pr := (prime mp).1
    have hi := pr.factorization_pos_of_dvd hn.2.ne' (d mp)
    by_contra! bad
    exact (mem_filter.mp mp).2 ((spec p).mpr ⟨pr,(prime mp).2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have gap' (p : ℕ) (mp : p∈ordinary n S) (lo : p<49468) : p∈core :=
    gap p (prime mp).1 (prime mp).2 (d mp) (fun sq=>(mem_filter.mp mp).2 ((spec p).mpr ⟨(prime mp).1,(prime mp).2,sq⟩)) lo
  have three := base (by decide : 3∈core)
  have five := base (by decide : 5∈core)
  have res (p : ℕ) (mp : p∈ordinary n S) (hi : 49468≤p) : p%3=1 := by
    have p0 : p%3≠0 := by
      intro m
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime mp).1).mp (Nat.dvd_of_mod_eq_zero m)
      omega
    by_contra! no
    have ds : 3∣FermatOddSources.shift n p := by
      rw [FermatOddSources.shift,e1 mp,pow_one]; omega
    have df : 3∣FermatOddSources.shift n 5 := by rw [FermatOddSources.shift,e1 five,pow_one]; decide
    have same := FermatOddSources.unique hn Nat.prime_three (by decide) (e1 three)
      (mem_of_mem_erase (mem_filter.mp mp).1) (mem_of_mem_erase (mem_filter.mp five).1) ds df
    omega
  exact ⟨base,gap',res⟩

end FermatTwoEven7933

/- If the smaller repeated odd prime is 3 modulo 4, it cannot divide
an even power plus one. The odd half of the larger repeated component's
shift is then a squarefree product of ordinary primes which are 1 modulo
12. The dyadic divisibility of their predecessors gives a sharper
restriction at the only possible small prime, 7933. -/
namespace FermatSquarefreeRow7933
open Finset FermatOddSources FermatActualExterior FermatBand7933

def half (n z : ℕ) := shift n z/2

theorem dyadic {p b e j : ℕ} (pp : p.Prime) (p2 : p≠2) (ed : 2^j∣e) (dvd : p∣1+b^e) :
    2^(j+1)∣p-1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  obtain ⟨m,hm⟩ := ed
  have neg : (-1:ZMod p)≠1 := by
    intro h
    have zero : (2:ZMod p)=0 := by linear_combination -h
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using zero)
    have q := Nat.le_of_dvd (by decide : 0<2) d
    have := pp.two_le
    omega
  let x := (b:ZMod p)^m
  have stage : x^(2^j) = -1 := by
    have zero := (ZMod.natCast_eq_zero_iff (1+b^e) p).mpr dvd
    push_cast at zero
    change ((b:ZMod p)^m)^(2^j) = -1
    rw [←pow_mul,Nat.mul_comm m,←hm]
    linear_combination zero
  have period : orderOf x=2^(j+1) := orderOf_eq_prime_pow (p:=2) (n:=j)
    (by rw [stage]; exact neg) (by rw [pow_succ,pow_mul,stage]; norm_num)
  have nz : x≠0 := by
    intro zero
    rw [zero,zero_pow (by positivity : 2^j≠0)] at stage
    exact one_ne_zero (neg_eq_zero.mp stage.symm)
  exact period ▸ ZMod.orderOf_dvd_card_sub_one nz

private theorem one {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (m : p∈ordinary n S) : n.factorization p=1 := by
  obtain ⟨pp,p2⟩ := prime m
  have dv := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp m).1)
  have pos := pp.factorization_pos_of_dvd hn.2.ne' dv
  by_contra! ne
  exact (mem_filter.mp m).2 ((spec p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

theorem row {n y z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (pair : S={y,z}) (yr : y%4=3)
    (ze : Even (n.factorization z)) (base : core⊆ordinary n S)
    (gap : ∀p∈ordinary n S,p<49468 → p∈core) :
    let T := half n z
    Odd T ∧ Squarefree T ∧ shift n z=2*(∏p∈T.primeFactors,p) ∧
    (∀p∈T.primeFactors,p∈ordinary n S ∧ p%12=1 ∧
      (∀j:ℕ,2^j∣n.factorization z → 3*2^(j+1)∣p-1) ∧
      (p<49468 → p=7933 ∧ n.factorization z%4=2)) := by
  let T := half n z
  have zm : z∈S := by simp [pair]
  obtain ⟨zp,z2,zsq⟩ := (spec z).mp zm
  have zd := (dvd_pow_self z (by decide : 2≠0)).trans zsq
  have zn := Nat.mem_primeFactors.mpr ⟨zp,zd,hn.2.ne'⟩
  have ge := (zp.pow_dvd_iff_le_factorization hn.2.ne').mp zsq
  have zodd := zp.odd_of_ne_two z2
  have zmod : z%4=1 ∨ z%4=3 := by have := Nat.odd_iff.mp zodd; omega
  have sq : z^2≡1 [MOD 4] := by
    change z^2%4=1%4
    rw [Nat.pow_mod]
    rcases zmod with h|h <;> rw [h]
  obtain ⟨j,hj⟩ := ze
  have ep : n.factorization z=2*j := by omega
  have sqr : z^(n.factorization z)≡1 [MOD 4] := by rw [ep,pow_mul]; simpa only [one_pow] using sq.pow j
  change z^(n.factorization z)%4=1%4 at sqr
  have form : shift n z=2*T := by dsimp [T,half,shift]; omega
  have odd : Odd T := by apply Nat.odd_iff.mpr; dsimp [T,half,shift]; omega
  have rd : T∣shift n z := form ▸ dvd_mul_left T 2
  have pf {p : ℕ} (m : p∈ordinary n S) := mem_of_mem_erase (mem_filter.mp m).1
  have ordinaryShift {p : ℕ} (m : p∈ordinary n S) : shift n p=p+1 := by
    simp only [shift,one hn spec m,pow_one,add_comm]
  have three := base (by decide : 3∈core)
  have five := base (by decide : 5∈core)
  have nineteen := base (by decide : 19∈core)
  have noFive : ¬5∣shift n z := by
    intro d
    have d5 : 5∣shift n 19 := by rw [ordinaryShift nineteen]; decide
    have e := unique hn (by decide : Nat.Prime 5) (by decide) (one hn spec five) zn (pf nineteen) d d5
    exact (mem_filter.mp nineteen).2 (e ▸ zm)
  have parts (p : ℕ) (pr : p.Prime) (dp : p∣T) : p∈ordinary n S ∧ p%12=1 := by
    have p2 : p≠2 := by rintro rfl; exact odd.not_two_dvd_nat dp
    have dvd := dp.trans rd
    have four := dyadic (j:=1) pr p2 (by rw [ep]; exact dvd_mul_right _ _) dvd
    have lower := pr.two_le
    have nz : p≠z := by
      intro same
      have own := dvd_pow_self z (by omega : n.factorization z≠0)
      have d : z∣1+z^n.factorization z := same ▸ dvd
      exact zp.not_dvd_one ((Nat.dvd_add_left own).mp d)
    have ny : p≠y := by intro eq; subst y; omega
    have out : p∉S := by simpa only [pair,mem_insert,mem_singleton,not_or] using And.intro ny nz
    have memP : p∈ordinary n S := mem_filter.mpr ⟨member hn zn pr p2 dvd,out⟩
    have r0 : p%3≠0 := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have r2 : p%3≠2 := by
      intro h
      have d3 : 3∣shift n p := by rw [ordinaryShift memP]; omega
      have d5 : 3∣shift n 5 := by rw [ordinaryShift five]; decide
      have eq := unique hn Nat.prime_three (by decide) (one hn spec three) (pf memP) (pf five) d3 d5
      exact noFive (eq ▸ dvd)
    exact ⟨memP,by omega⟩
  have free : Squarefree T := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pr sq
    have dp := (dvd_mul_right p p).trans sq
    have m := (parts p pr dp).1
    have all := (sq.trans rd).trans (dvd_prod_of_mem (shift n) zn)
    rw [total hn] at all
    have p2 := (prime m).2
    rw [←pow_two] at all
    have cop := ((Nat.coprime_primes pr Nat.prime_two).mpr p2).pow_left 2
    exact (mem_filter.mp m).2 ((spec p).mpr ⟨pr,p2,cop.dvd_of_dvd_mul_left all⟩)
  refine ⟨odd,free,?_,?_⟩
  · change shift n z=2*(∏p∈T.primeFactors,p)
    rw [Nat.prod_primeFactors_of_squarefree free]
    exact form
  intro p mp
  have pr := Nat.prime_of_mem_primeFactors mp
  have dp := Nat.dvd_of_mem_primeFactors mp
  obtain ⟨memP,r12⟩ := parts p pr dp
  have p2 := (prime memP).2
  have d3 : 3∣p-1 := by omega
  have more (j : ℕ) (ed : 2^j∣n.factorization z) : 3*2^(j+1)∣p-1 :=
    ((by decide : Nat.Coprime 3 2).pow_right _).mul_dvd_of_dvd_of_dvd d3 (dyadic pr p2 ed (dp.trans rd))
  refine ⟨memP,r12,more,?_⟩
  intro low
  have only : ∀r∈core,r%12=1 → r=7933 := by decide
  have eq := only p (gap p memP low) r12
  refine ⟨eq,?_⟩
  by_contra! no
  have dv : 2^2∣n.factorization z := by omega
  have hit := more 2 dv
  rw [eq] at hit
  exact (by decide : ¬3*2^(2+1)∣7933-1) hit

end FermatSquarefreeRow7933

/- An odd half-shift supported on ordinary primes is coprime to every
other component shift. For a repeated recipient three modulo four, the
full incoming valuation comes from ordinary odd primes when the binary
and repeated exponents are even. -/
namespace FermatRowExclusive7933
open Finset FermatActualExterior FermatOddSources FermatSquarefreeRow7933

private theorem simple {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (m : q∈ordinary n S) :
    n.factorization q=1 := by
  obtain ⟨qp,q2⟩ := prime m
  have d := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp m).1)
  have pos := qp.factorization_pos_of_dvd hn.2.ne' d
  by_contra! ne
  exact (mem_filter.mp m).2 ((spec q).mpr ⟨qp,q2,(qp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

theorem exclusive {n z T : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (zm : z∈n.primeFactors)
    (T0 : T≠0) (dt : T∣shift n z) (ordinaryT : T.primeFactors⊆ordinary n S) :
    ∀v∈n.primeFactors,v≠z → T.Coprime (shift n v) := by
  intro v vm ne
  apply Nat.coprime_of_dvd
  intro p pp dp dv
  have m := ordinaryT (Nat.mem_primeFactors.mpr ⟨pp,dp,T0⟩)
  exact ne (unique hn pp (prime m).2 (simple hn spec m) vm zm dv (dp.trans dt))

theorem incoming {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (qp : q.Prime) (qr : q%4=3) (ea : Even (padicValNat 2 n))
    (evenS : ∀r∈S,Even (n.factorization r)) :
    n.factorization q=∑p∈ordinary n S,(p+1).factorization q := by
  have q2 : q≠2 := by omega
  have vanish (b e : ℕ) (ee : Even e) : (1+b^e).factorization q=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro d
    have div := dyadic (j:=1) qp q2 (even_iff_two_dvd.mp ee) d
    change 4∣q-1 at div
    omega
  have budget := LTS1052S4E.source_budget hn two qp q2
  have bin : (2^padicValNat 2 n+1).factorization q=0 := by simpa only [add_comm] using vanish 2 _ ea
  rw [bin,zero_add] at budget
  let V := fun p:ℕ=>(1+p^n.factorization p).factorization q
  have restrict : (∑p∈ordinary n S,V p)=∑p∈n.primeFactors.erase 2,V p := by
    apply sum_subset (filter_subset _ _)
    intro p mp np
    apply vanish
    apply evenS
    by_contra ns
    exact np (mem_filter.mpr ⟨mp,ns⟩)
  calc
    n.factorization q = ∑p∈n.primeFactors.erase 2,V p := budget
    _ = ∑p∈ordinary n S,V p := restrict.symm
    _ = _ := sum_congr rfl (fun p mp=>by simp only [V,simple hn spec mp,pow_one,add_comm])

end FermatRowExclusive7933

/- A small recipient of the larger repeated shift cannot be the only
recipient congruent to thirteen modulo twenty-four. -/
namespace FermatRowCompanion7933
open Finset FermatActualExterior FermatOddSources FermatSquarefreeRow7933 FermatBand7933

theorem parity {C : Finset ℕ} (rows : ∀p∈C,p%4=1) (rem : (∏p∈C,p)%8=1) :
    Even (C.filter (fun p=>p%8=5)).card := by
  have per : ∀p∈C,p≡(if p%8=5 then 5 else 1) [MOD 8] := by
    intro p mp
    have := rows p mp
    change p%8=(if p%8=5 then 5 else 1)%8
    split <;> omega
  have all := Nat.ModEq.prod per
  rw [←Finset.prod_filter,Finset.prod_const] at all
  apply Nat.not_odd_iff_even.mp
  rintro ⟨j,hj⟩
  rw [hj,pow_succ,pow_mul] at all
  have powers := (show (5:ℕ)^2≡1 [MOD 8] by decide).pow j
  rw [one_pow] at powers
  have hit := all.trans (powers.mul_right 5)
  change (∏p∈C,p)%8=5%8 at hit
  omega

theorem companion {n y z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (pair : S={y,z}) (yr : y%4=3)
    (ze : Even (n.factorization z)) (zr : z%16=1) (base : core⊆ordinary n S)
    (gap : ∀p∈ordinary n S,p<49468 → p∈core) (small : 7933∣half n z) :
    ∃p∈(half n z).primeFactors,49468≤p ∧ p%24=13 := by
  let T := half n z
  obtain ⟨odd,fr,_,parts⟩ := row hn spec pair yr ze base gap
  have nz : T≠0 := by exact odd.pos.ne'
  have ordinary7933 := base (by decide : 7933∈core)
  have a : 7933∈T.primeFactors := Nat.mem_primeFactors.mpr ⟨(prime ordinary7933).1,small,nz⟩
  have lifted := (show z≡1 [MOD 16] from zr).pow (n.factorization z)
  rw [one_pow] at lifted
  change z^n.factorization z%16=1%16 at lifted
  have rem : (∏p∈T.primeFactors,p)%8=1 := by
    have freeT : Squarefree T := fr
    rw [Nat.prod_primeFactors_of_squarefree freeT]
    dsimp only [T,half,shift]
    omega
  have ev := parity (C:=T.primeFactors) (fun p mp=>by have := (parts p mp).2.1; omega) rem
  let A := T.primeFactors.filter (fun p=>p%8=5)
  have first : 7933∈A := mem_filter.mpr ⟨a,by decide⟩
  have nonempty : (A.erase 7933).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem first]
    have pos := card_pos.mpr ⟨7933,first⟩
    change Even A.card at ev
    obtain ⟨k,hk⟩ := ev
    omega
  obtain ⟨p,pm⟩ := nonempty
  obtain ⟨ne,pa⟩ := mem_erase.mp pm
  obtain ⟨mt,m8⟩ := mem_filter.mp pa
  obtain ⟨_,m12,_,only⟩ := parts p mt
  exact ⟨p,mt,by by_contra! lo; exact ne (only lo).1,by omega⟩

end FermatRowCompanion7933

/- In the two-prime case, the larger repeated prime receives even
valuation from the smaller prime's shifted prime power. Its odd valuation
in the full binary source must be matched by an ordinary odd supplier. -/
namespace FermatCrossValuation7933
open Finset FermatActualExterior FermatBand7933 FermatOddSources
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.Arithmetic (oddValOfUnique)

private theorem single {n p:ℕ} {S:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (spec:∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (mem:p∈ordinary n S) : n.factorization p=1 := by
  obtain ⟨pr,np⟩ := prime mem
  have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp mem).1))
  by_contra! ne
  exact (mem_filter.mp mem).2 ((spec p).mpr ⟨pr,np,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

private theorem even_of_unique {T z:ℕ} (zp:z.Prime) (zr:z%3=2) (tr:T%3=1)
    (unique:∀p:ℕ,p.Prime → p∣T → p%3=2 → p=z) : Even (T.factorization z) := by
  have nz : T≠0 := by omega
  have r : (z*T)%3=2 := by rw [Nat.mul_mod,zr,tr]
  have e := oddValOfUnique zp zr r (fun p pr dv res=>by
    rcases pr.dvd_mul.mp dv with d|d
    · exact (Nat.prime_dvd_prime_iff_eq pr zp).mp d
    · exact unique p pr d res)
  rw [←Nat.factorization_def _ zp,Nat.factorization_mul zp.ne_zero nz,Finsupp.add_apply,zp.factorization_self] at e
  obtain ⟨j,hj⟩ := e
  exact ⟨j,by omega⟩

theorem cross {n y z:ℕ} {S:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (spec:∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (pair:S={y,z})
    (yl:25000≤y) (ey:Even (n.factorization y)) (zr:z%3=2)
    (base:core⊆ordinary n S) (regular:∀p∈ordinary n S,49468≤p → p%3=1)
    (gap:∀p∈ordinary n S,p<49468 → p∈core) : Even ((shift n y).factorization z) := by
  have ym : y∈S := by simp [pair]
  have zm : z∈S := by simp [pair]
  obtain ⟨yp,y2,ys⟩ := (spec y).mp ym
  obtain ⟨zp,z2,_⟩ := (spec z).mp zm
  have ypfn := Nat.mem_primeFactors.mpr ⟨yp,(dvd_pow_self y (by decide : 2≠0)).trans ys,hn.2.ne'⟩
  have pos := (yp.pow_dvd_iff_le_factorization hn.2.ne').mp ys
  have no3 : y%3≠0 := by
    intro rem
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three yp).mp (Nat.dvd_of_mod_eq_zero rem)
    omega
  have ypar := Nat.odd_iff.mp (yp.odd_of_ne_two y2)
  have mod12 : y^2≡1 [MOD 12] := by
    change y^2%12=1%12
    rw [Nat.pow_mod]
    have cases : y%12=1 ∨ y%12=5 ∨ y%12=7 ∨ y%12=11 := by omega
    rcases cases with h|h|h|h <;> rw [h]
  obtain ⟨j,hj⟩ := ey
  have eq : n.factorization y=2*j := by omega
  have res : y^n.factorization y≡1 [MOD 12] := by
    rw [eq,pow_mul]; simpa only [one_pow] using mod12.pow j
  change y^n.factorization y%12=1%12 at res
  let T := shift n y/2
  have form : shift n y=2*T := by dsimp [T,shift]; omega
  have odd : Odd T := by apply Nat.odd_iff.mpr; dsimp [T,shift]; omega
  have rem : T%3=1 := by dsimp [T,shift]; omega
  have five := base (by decide : 5∈core)
  have teen := base (by decide : 19∈core)
  have no5 : ¬5∣shift n y := by
    intro d
    have used : 5∣shift n 19 := by rw [shift,single hn spec teen,pow_one]; decide
    have same := unique hn (by decide : Nat.Prime 5) (by decide) (single hn spec five) ypfn
      (mem_of_mem_erase (mem_filter.mp teen).1) d used
    omega
  have val := even_of_unique zp zr rem (fun p pr dp r=>by
    have p2 : p≠2 := by rintro rfl; exact odd.not_two_dvd_nat dp
    have d : p∣shift n y := dp.trans (form ▸ dvd_mul_left T 2)
    have od := member hn ypfn pr p2 d
    by_contra ne
    have py : p≠y := by
      rintro rfl
      exact pr.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self p (by omega : n.factorization p≠0))).mp d)
    have mp : p∈ordinary n S := mem_filter.mpr ⟨od,by simpa only [pair,mem_insert,mem_singleton,not_or] using And.intro py ne⟩
    by_cases big : 49468≤p
    · have := regular p mp big; omega
    · have h := (by decide : ∀q∈core,q%3=2 → q=5) p (gap p mp (by omega)) r
      exact no5 (h ▸ d))
  rw [form,Nat.factorization_mul (by decide) (by omega : T≠0),Finsupp.add_apply]
  have n2 : ¬z∣2 := fun d=>z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp d)
  simpa only [Nat.factorization_eq_zero_of_not_dvd n2,zero_add] using val

end FermatCrossValuation7933

/- In the rank-two branch, an ordinary prime at least four times the
large repeated prime minus one supplies it to odd order. -/
namespace FermatOrdinaryCarrier7933
open Finset FermatActualExterior FermatBand7933 FermatOddSources

private theorem odd_balance {e r s:ℕ} (ee:Even e) (ro:Odd r) (eq:e=r+s) : Odd s := by
  obtain ⟨a,ha⟩ := ee
  obtain ⟨b,hb⟩ := ro
  apply Nat.odd_iff.mpr
  omega

private theorem multiple {p z:ℕ} (po:Odd p) (zo:Odd z) (pr:p%3=1) (zr:z%3=2) (d:z∣p+1) :
    4*z-1≤p := by
  obtain ⟨m,hm⟩ := d
  have pp := Nat.odd_iff.mp po
  have zp := Nat.odd_iff.mp zo
  have large : 4≤ m := by
    by_contra! h
    interval_cases m <;> omega
  have comp := Nat.mul_le_mul_left z large
  rw [←hm,Nat.mul_comm z 4] at comp
  omega

theorem donor {n y z:ℕ} {S:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (pair:S={y,z})
    (yl:25000≤y) (zl:50000≤z) (ey:Even (n.factorization y)) (ez:Even (n.factorization z)) (zr:z%3=2)
    (oddroot:Odd ((2^padicValNat 2 n+1).factorization z))
    (base:core⊆ordinary n S) (regular:∀p∈ordinary n S,49468≤p → p%3=1)
    (gap:∀p∈ordinary n S,p<49468 → p∈core) :
    ∃p∈ordinary n S,n.factorization p=1 ∧ Odd ((p+1).factorization z) ∧ 4*z-1≤p := by
  have zm : z∈S := by simp [pair]
  obtain ⟨zp,z2,zsq⟩ := (spec z).mp zm
  have pos := (zp.pow_dvd_iff_le_factorization hn.2.ne').mp zsq
  have no : ¬z∣shift n z := by
    intro d
    exact zp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self z (by omega : n.factorization z≠0))).mp d)
  have ev := FermatCrossValuation7933.cross hn spec pair yl ey zr base regular gap
  have budget := LTS1052S4E.source_budget hn two zp z2
  have os := odd_balance ez oddroot budget
  have card := (Finset.odd_sum_iff_odd_card_odd _).mp os
  obtain ⟨p,pm⟩ := Finset.card_pos.mp card.pos
  obtain ⟨m,od⟩ := mem_filter.mp pm
  change Odd ((shift n p).factorization z) at od
  have away : p∉S := by
    intro mp
    rw [pair,mem_insert,mem_singleton] at mp
    rcases mp with pY|pZ
    · exact (Nat.not_even_iff_odd.mpr (pY ▸ od)) ev
    · subst p
      rw [Nat.factorization_eq_zero_of_not_dvd no] at od
      exact Nat.not_odd_zero od
  have ord : p∈ordinary n S := mem_filter.mpr ⟨m,away⟩
  obtain ⟨pp,p2⟩ := prime ord
  have dv := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase m)
  have one : n.factorization p=1 := by
    have pos := pp.factorization_pos_of_dvd hn.2.ne' dv
    by_contra! ne
    exact away ((spec p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  rw [shift,one,pow_one,add_comm] at od
  have supplies : z∣p+1 := Nat.dvd_of_factorization_pos od.pos.ne'
  have low := Nat.le_of_dvd (Nat.succ_pos p) supplies
  have r := regular p ord (by omega)
  exact ⟨p,ord,one,od,multiple (pp.odd_of_ne_two p2) (zp.odd_of_ne_two z2) r zr supplies⟩
end FermatOrdinaryCarrier7933

/- A squarefree odd half-shift is coprime to its own exponent. This is
the prime-exponent LTE step used in the F6 analysis, with an arbitrary
base and exponent. -/
namespace FermatK4LayerCoprime

theorem common_square {x e p : ℕ} (pp : p.Prime) (p2 : p≠2)
    (index : p∣e) (hit : p∣x^e+1) : p^2∣x^e+1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  obtain ⟨m,em⟩ := index
  let b := x^m
  have pow : b^p=x^e := by dsimp [b]; rw [←pow_mul,em,mul_comm m]
  rw [←pow] at hit ⊢
  have z := (ZMod.natCast_eq_zero_iff (b^p+1) p).mpr hit
  push_cast at z
  rw [ZMod.pow_card] at z
  have root : p∣b+1 := (ZMod.natCast_eq_zero_iff (b+1) p).mp (by push_cast; exact z)
  have no : ¬p∣b := fun d=>pp.not_dvd_one ((Nat.dvd_add_right d).mp root)
  have pos := pp.factorization_pos_of_dvd (by omega : b+1≠0) root
  rw [Nat.factorization_def _ pp] at pos
  have op := pp.odd_of_ne_two p2
  have lte := padicValNat.pow_add_pow (x:=b) (y:=1) op root no (n:=p) op
  rw [one_pow,padicValNat.self pp.one_lt] at lte
  apply (pp.pow_dvd_iff_le_factorization (by omega : b^p+1≠0)).mpr
  rw [Nat.factorization_def _ pp]
  omega

theorem coprime {b e T : ℕ} (odd : Odd T) (free : Squarefree T) (dec : b^e+1=2*T) :
    e.Coprime T := by
  apply Nat.coprime_of_dvd
  intro p pp de dt
  have p2 : p≠2 := by rintro rfl; exact odd.not_two_dvd_nat dt
  have hit : p∣b^e+1 := dec ▸ dt.mul_left 2
  have sq := common_square pp p2 de hit
  rw [dec] at sq
  have co := ((Nat.coprime_primes pp Nat.prime_two).mpr p2).pow_left 2
  exact (Nat.squarefree_iff_prime_squarefree.mp free) p pp (by
    rw [←pow_two]
    exact co.dvd_of_dvd_mul_left sq)

end FermatK4LayerCoprime
