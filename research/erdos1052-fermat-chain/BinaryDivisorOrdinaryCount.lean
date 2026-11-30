import BinaryPartnerPeriodStructure
import BinaryPartnerPeriodWindow
import TwelfthOrdinaryChoices
import BinaryPrimitiveLayers
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Any prime divisor of the binary component in the partner window has one
of the 425 recorded periods and multipliers. Below 2500001 no two recorded
values are related by p−1 = 2(x−1) or 4(x−1). -/
namespace FermatSmallBinaryRoots
open FermatK4MultiplierWindow FermatBinaryPartition FermatGlobalPartnerPeriod
open FermatGlobalPeriodTable

def value (t:ℕ×ℕ) : ℕ := 192*t.1*t.2+1

theorem recorded {n t m y:ℕ} (h:Branch n t m) (yp:y.Prime) (ne:y≠65537)
    (yl:40423≤y) (yh:y<17000000) (full:y∣seed n) :
    ∃row∈pairs,y=value row := by
  let e:=period y
  let _ : Fact y.Prime := ⟨yp⟩
  have bin : y∣2^(16*m)+1 := by simpa only [seed,h.exponent] using full
  have cast := (ZMod.natCast_eq_zero_iff _ _).mpr bin
  push_cast at cast
  have neg : (2:ZMod y)^(16*m) = -1 := eq_neg_of_add_eq_zero_left cast
  have seedPower : (-((2:ZMod y)^16))^m=1 := by rw [h.odd.neg_pow,←pow_mul,neg,neg_neg]
  have em : e∣m := orderOf_dvd_of_pow_eq_one seedPower
  have eu : -((2:ZMod y)^16)≠0 := by intro z; rw [z,zero_pow h.odd.pos.ne'] at seedPower; exact zero_ne_one seedPower
  have ey : e∣y-1 := ZMod.orderOf_dvd_card_sub_one eu
  have ep : 0 < e := Nat.pos_of_dvd_of_pos em h.odd.pos
  have eo:=h.odd.of_dvd_nat em
  have raw : y∣2^(16*e)+1 := by
    have v : (-((2:ZMod y)^16))^e=1 := pow_orderOf_eq_one _
    rw [eo.neg_pow,←pow_mul] at v
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -v
  have non1 : e≠1 := by
    intro z
    have yd : y∣65537 := by simpa [z] using raw
    exact ne ((Nat.prime_dvd_prime_iff_eq yp (by norm_num1)).mp yd)
  have rough (p : ℕ) (pp:p.Prime) (pe:p∣e) := FermatK4First193.least_prime h pp (pe.trans em)
  have emin := (rough _ (Nat.minFac_prime non1) (Nat.minFac_dvd e)).trans (Nat.minFac_le ep)
  have res:=FermatBinaryCongruences.other_residue h yp ne full (fun minor fresh=>FermatMinorityPartnerFree.off h fresh minor)
  have nd3 : ¬3∣e := fun dv=>by have:=rough 3 (by decide) dv; omega
  have cop : (192:ℕ).Coprime e := by
    change (2^6*3 : ℕ).Coprime e
    exact Nat.coprime_mul_iff_left.mpr
      ⟨eo.coprime_two_left.pow_left 6,(by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr nd3⟩
  have div := cop.mul_dvd_of_dvd_of_dvd (by omega : 192∣y-1) ey
  have cap := Nat.le_of_dvd (show 0 < y-1 by omega) div
  obtain ⟨k,shape⟩:=div
  have yk : y=192*e*k+1 := by omega
  exact ⟨(e,k),window emin (by omega) rough yk yl yh raw,yk⟩

private def small := (pairs.map value).filter (· ≤ 2500000)
private def lower := (pairs.map value).filter (· ≤ 1250001)
private def separated (x p:ℕ) := decide (p≠2*x-1 ∧ p≠4*x-3)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem check : lower.all (fun x=>small.all (separated x))=true := by decide +kernel

theorem separate {n t m x p:ℕ} (h:Branch n t m) (xp:x.Prime) (pp:p.Prime)
    (xn:x≠65537) (pn:p≠65537) (xl:40423≤x) (xh:x<17000000)
    (pl:40423≤p) (ph:p≤2500000) (xd:x∣seed n) (pd:p∣seed n) :
    p≠2*x-1 ∧ p≠4*x-3 := by
  by_cases size:x≤1250001
  · obtain ⟨a,am,ax⟩:=recorded h xp xn xl xh xd
    obtain ⟨b,bm,bp⟩:=recorded h pp pn pl (by omega) pd
    have xm : x∈lower:=List.mem_filter.mpr ⟨List.mem_map.mpr ⟨a,am,ax.symm⟩,decide_eq_true size⟩
    have pm : p∈small:=List.mem_filter.mpr ⟨List.mem_map.mpr ⟨b,bm,bp.symm⟩,decide_eq_true ph⟩
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check x xm) p pm)
  · omega

end FermatSmallBinaryRoots

/- The two smallest ordinary primes outside the ten fixed primes cannot
both divide the binary component. If the repeated partner divides it,
both ordinary primes lie outside the component. -/
namespace FermatSmallOrdinaryRoots
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933

private theorem first_shape {q y:ℕ} (yl:40423≤y) (res:16∣q-1)
    (row:q=63463 ∨ q=131071 ∨ q=155383 ∨ q=2*y-1 ∨ q=4*y-1) :
    q=2*y-1 := by rcases row with e|e|e|e|e <;> omega

private theorem second_shape {q r y i d:ℕ} (ql:63463≤q) (qr:q<r) (rp:r.Prime)
    (res:32∣r-1) (ip:0 < i) (dd:d∈FermatTwelfthCandidates.lowOdds q y 65537)
    (eq:r+1=2^i*d) : r=2*y-1 ∨ (r=2*q-1 ∧ 16∣q-1) := by
  have one:i=1:=by
    by_contra diff
    have ii:2 ≤ i:=by omega
    have dv:4∣r+1:=eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 ii) d
    omega
  rw [one,pow_one] at eq
  simp only [FermatTwelfthCandidates.lowOdds,mem_insert,mem_singleton] at dd
  rcases dd with e|e|e|e|e|e|e
  all_goals subst d
  all_goals try omega
  have dv:3∣r:=by omega
  have eq3:3=r:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp dv
  omega

theorem two_rows {n y m:ℕ} (h:Branch n y m) (ne:y≠65537) (a48:48≤n.factorization 2) :
    ∃q∈outside n y, ∃r∈outside n y, q<r ∧ r≤2500000 ∧
      (¬q∣seed n ∨ ¬r∣seed n) ∧ (y∣seed n → ¬q∣seed n ∧ ¬r∣seed n) := by
  have order : ({65537,y}:Finset ℕ)={y,65537} := pair_comm _ _
  have spec : ∀p : ℕ,p∈({y,65537}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by simpa only [←order] using h.repeats
  have known := base h
  have two := Nat.dvd_of_mem_primeFactors (binary h)
  have yl:=h.lower
  obtain ⟨q,qm,r,rm,qr,qc,rc,_,_,row,⟨i,ip,d,dd,eq⟩,_⟩:=
    FermatTwelfthCandidatePair.pair h.perfect two spec ne (by omega) (Or.inl ⟨rfl,yl⟩) a48
      (order ▸ known) (FermatCoreGap.gap h.perfect spec (order ▸ known))
  change q<177482 at qc
  change r≤2500000 at rc
  simp only [if_true] at dd
  rw [←order] at qm rm
  have ro:r∈outside n y:=mem_sdiff.mpr ⟨(mem_sdiff.mp rm).1,fun c=>(mem_sdiff.mp rm).2 (mem_insert_of_mem c)⟩
  have ql:63463≤q:=by rcases row with e|e|e|e|e <;> omega
  have qp:=prime (mem_sdiff.mp qm).1
  have rp:=prime (mem_sdiff.mp rm).1
  have yp:=((h.repeats y).mp (by simp)).1
  have qn:q≠65537:=fun e=>(mem_filter.mp (mem_sdiff.mp qm).1).2 (by simp [e])
  have rn:r≠65537:=fun e=>(mem_filter.mp (mem_sdiff.mp rm).1).2 (by simp [e])
  have res (p:ℕ) (pp:p.Prime) (nt:p≠2) (dv:p∣seed n) : 32∣p-1 :=
    FermatExceptionalBase.binary_residue pp nt (by simpa only [seed,h.exponent] using dv)
  have qs (dv:q∣seed n) : q=2*y-1 :=
    first_shape yl ((by decide : 16∣32).trans (res q qp.1 qp.2 dv)) row
  have rs (dv:r∣seed n) := second_shape ql qr rp.1 (res r rp.1 rp.2 dv) ip dd eq
  refine ⟨q,qm,r,ro,qr,rc,?_,?_⟩
  · by_cases qd:q∣seed n
    · right
      intro rd
      rcases rs rd with sy|⟨sq,_⟩
      · have := qs qd; omega
      · exact (FermatSmallBinaryRoots.separate h qp.1 rp.1 qn rn (by omega) (by omega)
          (by omega) rc qd rd).1 sq
    · exact Or.inl qd
  · intro yd
    constructor
    · intro qd
      exact (FermatSmallBinaryRoots.separate h yp qp.1 ne qn yl h.upper (by omega) (by omega) yd qd).1 (qs qd)
    · intro rd
      have sep:=FermatSmallBinaryRoots.separate h yp rp.1 ne rn yl h.upper (by omega) rc yd rd
      rcases rs rd with sy|⟨sq,sixteen⟩
      · exact sep.1 sy
      · have := first_shape yl sixteen row
        exact sep.2 (by omega)

end FermatSmallOrdinaryRoots

/- The divisor layers of the odd multiplier, the ten ordinary core
primes and the ordinary primes outside the binary component give a lower
bound for the total number of ordinary odd primes. -/
namespace FermatDivisorOrdinaryCount
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933

private theorem cover {n y m p:ℕ} (h:Branch n y m) (hp:p∈(seed n).primeFactors) :
    p=65537 ∨ (p=y ∧ y∣seed n) ∨ p∈roots n y := by
  have pp:=Nat.prime_of_mem_primeFactors hp
  have pd:=Nat.dvd_of_mem_primeFactors hp
  by_cases z:p=65537
  · exact Or.inl z
  by_cases t:p=y
  · exact Or.inr (Or.inl ⟨t,t ▸ pd⟩)
  have nt:p≠2:=by
    intro eq
    subst p
    have := dvd_pow_self 2 (show n.factorization 2≠0 by have:=h.exponent; have:=h.odd.pos; omega)
    unfold seed at pd
    omega
  have mem:=EarlierPairArithmetic.FermatOddSources.member h.perfect (binary h) pp nt
    (by simpa only [seed,EarlierPairArithmetic.FermatOddSources.shift,add_comm] using pd)
  have op:p∈ordinary n {65537,y}:=mem_filter.mpr ⟨mem,by simp [z,t]⟩
  exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨op,fun c=>base_free h c pd⟩,pd⟩))

private theorem cost {p:ℕ} (small:p≤2500000) : (p+1).factorization 2≤21 := by
  by_contra! anti
  have dvd : 2^22∣p+1 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr anti
  have := Nat.le_of_dvd (show 0 < p+1 by omega) dvd
  omega

theorem extra {n y m q r:ℕ} (h:Branch n y m) (ne:y≠65537)
    (ey:Even (n.factorization y)) (ez:Even (n.factorization 65537))
    (a48:48≤n.factorization 2) (qr:q<r) (small:r≤2500000) :
    ∃p∈remainder n y,p≠q ∧ p≠r := by
  classical
  by_contra missing
  have sub:remainder n y⊆{q,r}:=by
    intro p hp
    by_contra miss
    exact missing ⟨p,hp,fun e=>miss (by simp [e]),fun e=>miss (by simp [e])⟩
  have budget:=FermatRemainderMass.mass h ne ey ez
  have total: (∑p∈remainder n y,(p+1).factorization 2) ≤ ∑p∈({q,r}:Finset ℕ),(p+1).factorization 2 :=
    sum_le_sum_of_subset sub
  simp only [sum_insert (show q∉({r}:Finset ℕ) by simpa using qr.ne),sum_singleton] at total
  have c1:=cost (p:=q) (by omega)
  have c2:=cost small
  have fl:=FermatK4First193.lower_exponent h a48
  omega

theorem count {n y m:ℕ} (h:Branch n y m) (ne:y≠65537)
    (ey:Even (n.factorization y)) (ez:Even (n.factorization 65537)) (a48:48≤n.factorization 2) :
    m.divisors.card+11 ≤ (ordinary n {65537,y}).card := by
  classical
  let B:=roots n y
  let R:=remainder n y
  obtain ⟨q,qm,r,rm,qr,small,one,both⟩:=FermatSmallOrdinaryRoots.two_rows h ne a48
  obtain ⟨p,pm,pq,pr⟩:=extra h ne ey ez a48 qr small
  have qq (miss:¬q∣seed n):q∈R:=mem_filter.mpr ⟨qm,miss⟩
  have rr (miss:¬r∣seed n):r∈R:=mem_filter.mpr ⟨rm,miss⟩
  have two {u:ℕ} (um:u∈R) (pu:p≠u) : 2≤R.card:=by
    have sub:({p,u}:Finset ℕ)⊆R:=insert_subset pm (singleton_subset_iff.mpr um)
    simpa [pu] using card_le_card sub
  have bs: B.card+R.card=(outside n y).card:=
    card_filter_add_card_filter_not (s:=outside n y) (fun u=>u∣seed n)
  have split:=card_sdiff_add_card_eq_card (base h)
  change (outside n y).card+core.card=(ordinary n {65537,y}).card at split
  have cs:core.card=10:=by decide +kernel
  have divs:=FermatPrimitiveBinaryLayers.divisor_count h
  by_cases yd:y∣seed n
  · obtain ⟨q0,r0⟩:=both yd
    have sub:({p,q,r}:Finset ℕ)⊆R:=insert_subset pm (insert_subset (qq q0) (singleton_subset_iff.mpr (rr r0)))
    have three:3≤R.card:=by simpa [pq,pr,qr.ne] using card_le_card sub
    have upper:(seed n).primeFactors⊆insert 65537 (insert y B):=by
      intro u um
      rcases cover h um with e|⟨e,_⟩|c
      · simp [e]
      · simp [e]
      · exact mem_insert_of_mem (mem_insert_of_mem c)
    have le:=card_le_card upper
    have l1:=card_insert_le 65537 (insert y B)
    have l2:=card_insert_le y B
    omega
  · have twoR:2≤R.card:=one.elim (fun no=>two (qq no) pq) (fun no=>two (rr no) pr)
    have upper:(seed n).primeFactors⊆insert 65537 B:=by
      intro u um
      rcases cover h um with e|⟨_,d⟩|c
      · simp [e]
      · exact (yd d).elim
      · exact mem_insert_of_mem c
    have le:=card_le_card upper
    have l1:=card_insert_le 65537 B
    omega

theorem nonsquare {n y m:ℕ} (h:Branch n y m) (ne:y≠65537)
    (ey:Even (n.factorization y)) (ez:Even (n.factorization 65537)) (a48:48≤n.factorization 2)
    (ns:¬IsSquare m) : m.divisors.card+12 ≤ (ordinary n {65537,y}).card := by
  have lower:=count h ne ey ez a48
  have yl:=h.lower
  have b:=base h
  obtain ⟨j,ev⟩:=FermatOutsideParity.even_card h.perfect (Nat.dvd_of_mem_primeFactors (binary h))
    h.repeats ne.symm (by decide) (by omega) b
  have split:=card_sdiff_add_card_eq_card b
  have cs:core.card=10:=by decide +kernel
  have even:2∣m.divisors.card:=by
    by_contra odd
    apply ns
    rw [Nat.card_divisors h.odd.pos.ne'] at odd
    rw [Nat.prod_primeFactors_pow_factorization h.odd.pos.ne']
    apply Finset.isSquare_prod
    intro p hp
    apply Even.isSquare_pow
    apply even_iff_two_dvd.mpr
    have nd:¬2∣m.factorization p+1:=fun dv=>odd (dv.trans (dvd_prod_of_mem (fun q=>m.factorization q+1) hp))
    omega
  omega

end FermatDivisorOrdinaryCount

#print axioms FermatSmallBinaryRoots.recorded
#print axioms FermatSmallBinaryRoots.separate
#print axioms FermatSmallOrdinaryRoots.two_rows
#print axioms FermatDivisorOrdinaryCount.extra
#print axioms FermatDivisorOrdinaryCount.count
#print axioms FermatDivisorOrdinaryCount.nonsquare
