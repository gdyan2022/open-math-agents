import FermatFixed8039CleanRoots
import BinaryFixedBoxRules
import BinarySeedResidues

/-! Every small ordinary factor of a clean binary root's successor
lies in an unspent slot of the finite pool. The complete squarefree
product of these slots carries the signed-order congruence. -/
namespace FermatFixed8039RootSubset
open Finset FermatFixed8039Phase FermatFixed8039BinaryBlocks FermatK4MultiplierWindow
open FermatBinaryPartition FermatActualExterior FermatBand7933 FermatK4CutoffPrimes
open FermatOddSources
open FermatFixedBox (front Bounds)

theorem root_arithmetic {n m q d A:ℕ} (h:Branch n y m) (pm:q∈pool n d)
    (od:Odd d) (yd:y∣d) (form:q+1=2*A) : 32*y∣A-1 ∧ q∣65536^d+1:=by
  have seedQ:=(mem_filter.mp pm).1
  have po:q∈ordinary n {65537,y}:=(mem_sdiff.mp (mem_filter.mp seedQ).1).1
  obtain ⟨qp,qt⟩:=prime po
  let _ : Fact q.Prime:=⟨qp⟩
  have nz:(-(65536:ZMod q))≠0:=by
    intro e
    have off:q∣65536:=(ZMod.natCast_eq_zero_iff _ _).mp (by simpa only [Nat.cast_ofNat] using neg_eq_zero.mp e)
    exact qt ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow (show q∣2^16 from off)))
  have ord:rank q=d:=(mem_filter.mp pm).2
  have per:=ZMod.orderOf_dvd_card_sub_one nz
  change rank q∣q-1 at per
  rw [ord] at per
  have ypre:=yd.trans per
  have orig:=(mem_filter.mp seedQ).2
  rw [seed,h.exponent] at orig
  have two:=FermatBinaryCongruences.residue64 qp qt orig
  have ge:=qp.two_le
  have factor:2*(A-1)=q-1:=by omega
  have low:32∣A-1:=Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
    (show 2*32∣2*(A-1) by rw [factor]; exact two)
  have ylow:y∣A-1:=(by decide : y.Coprime 2).dvd_of_dvd_mul_left (factor ▸ ypre)
  refine ⟨(by decide : (32:ℕ).Coprime y).mul_dvd_of_dvd_of_dvd low ylow,?_⟩
  have root:(-(65536:ZMod q))^d=1:=by
    rw [←ord]
    exact pow_orderOf_eq_one _
  rw [od.neg_pow] at root
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  linear_combination -root

theorem subset {n m q d B:ℕ} {X Y P:Finset ℕ} (h:Branch n y m) (pm:q∈pool n d)
    (od:Odd d) (yd:y∣d) (clean:¬y∣q+1 ∧ ¬65537∣q+1)
    (separate:q∉Y) (box:Bounds X Y P) (legal:X⊆outside n y)
    (cover:∀r∈outside n y,r ≤ B → r∈X)
    (low:∀r∈ordinary n {65537,y},r∣q+1 → r ≤ B) :
    ∃S:Finset ℕ,S⊆((front∪(P.filter (· ≤ B))).filter (fun r=>∀p∈Y,¬r∣p+1)) ∧
      q+1=2*(∏r∈S,r) ∧ 32*y∣(∏r∈S,r)-1 ∧ q∣65536^d+1:=by
  classical
  let A:=(q+1)/2
  have root:=(mem_filter.mp pm).1
  have outsideQ:=(mem_filter.mp root).1
  have qo:q∈ordinary n {65537,y}:=(mem_sdiff.mp outsideQ).1
  have qcore:q∉core:=(mem_sdiff.mp outsideQ).2
  have ar {p:ℕ} (po:p∈ordinary n {65537,y}):n.factorization p=1:=
    simple h (mem_of_mem_erase (mem_filter.mp po).1) (ne_of_mem_erase (mem_filter.mp po).1)
      (fun e=>(mem_filter.mp po).2 (by simp [e])) (fun e=>(mem_filter.mp po).2 (by simp [e]))
  have nf {p:ℕ} (po:p∈ordinary n {65537,y}):p∈n.primeFactors:=mem_of_mem_erase (mem_filter.mp po).1
  have repeated {r p:ℕ} (ro:r∈ordinary n {65537,y}) (po:p∈ordinary n {65537,y})
      (rq:r∣q+1) (rp:r∣p+1) : q=p:=
    unique h.perfect (prime ro).1 (prime ro).2 (ar ro) (nf qo) (nf po)
      (by simpa only [shift,ar qo,pow_one,add_comm (1:ℕ)] using rq)
      (by simpa only [shift,ar po,pow_one,add_comm (1:ℕ)] using rp)
  have even:2∣q+1:=((prime qo).1.odd_of_ne_two (prime qo).2).add_one.two_dvd
  have form:q+1=2*A:=(Nat.mul_div_cancel' even).symm
  have data:=root_arithmetic h pm od yd form
  have no2:¬2∣A:=by
    have cost:=root_cost h root
    intro div
    have four:2^2∣q+1:=by rw [form]; exact Nat.mul_dvd_mul_left 2 div
    have too:2 ≤ (q+1).factorization 2:=(Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mp four
    omega
  have zero:A≠0:=by intro e; rw [e,Nat.mul_zero] at form; omega
  have parts {r:ℕ} (rm:r∈A.primeFactors):r∈ordinary n {65537,y} ∧ r∣q+1:=by
    have rd:=Nat.dvd_of_mem_primeFactors rm
    have edge:r∣q+1:=form ▸ dvd_mul_of_dvd_right rd 2
    have r2:r≠2:=fun e=>no2 (e ▸ rd)
    have ry:r≠y:=fun e=>clean.1 (e ▸ edge)
    have rz:r≠65537:=fun e=>clean.2 (e ▸ edge)
    have mem:=member h.perfect (nf qo) (Nat.prime_of_mem_primeFactors rm) r2
      (by simpa only [shift,ar qo,pow_one,add_comm (1:ℕ)] using edge)
    exact ⟨mem_filter.mpr ⟨mem,by simp [ry,rz]⟩,edge⟩
  have free:Squarefree A:=by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r rp square
    have mem:=parts (Nat.mem_primeFactors.mpr ⟨rp,(dvd_mul_right r r).trans square,zero⟩)
    have source:A∣shift n q:=by rw [shift,ar qo,pow_one,add_comm,form]; exact dvd_mul_left _ _
    have all:r*r∣2*n:=(square.trans source).trans ((total h.perfect) ▸ dvd_prod_of_mem (shift n) (nf qo))
    rw [←pow_two] at all
    have cop:=((Nat.coprime_primes rp Nat.prime_two).mpr (prime mem.1).2).pow_left 2
    exact (mem_filter.mp mem.1).2 ((h.repeats r).mpr ⟨rp,(prime mem.1).2,cop.dvd_of_dvd_mul_left all⟩)
  have mult:=Nat.prod_primeFactors_of_squarefree free
  refine ⟨A.primeFactors,?_,by simpa only [mult] using form,by simpa only [mult] using data.1,data.2⟩
  intro r rm
  obtain ⟨ordinaryR,edge⟩:=parts rm
  have small:=low r ordinaryR edge
  apply mem_filter.mpr
  constructor
  · by_cases mc:r∈core
    · apply mem_union_left
      by_contra off
      have used:∀r∈core,r∉front → ∃s∈core,r∣s+1:=by decide +kernel
      obtain ⟨s,sm,dv⟩:=used r mc off
      exact qcore ((repeated ordinaryR (base h sm) edge dv) ▸ sm)
    · exact mem_union_right _ (mem_filter.mpr ⟨box.upper (cover r (mem_sdiff.mpr ⟨ordinaryR,mc⟩) small),small⟩)
  · intro p py used
    have po: p∈ordinary n {65537,y}:=(mem_sdiff.mp (legal (box.lower py))).1
    exact separate ((repeated ordinaryR po edge used) ▸ py)

theorem window {n m q d:ℕ} {X Y P:Finset ℕ} (h:Branch n y m) (pm:q∈pool n d)
    (od:Odd d) (yd:y∣d) (clean:¬y∣q+1 ∧ ¬65537∣q+1)
    (high:3000000000000000<q) (box:Bounds X Y P) (legal:X⊆outside n y)
    (atCut:∀p∈X,p≤3000000000000000) (cover:∀p∈outside n y,p≤100000000000000 → p∈X)
    (low:∀p∈ordinary n {65537,y},p∣q+1 → p ≤ 100000000000000) :
    ∃S:Finset ℕ,S⊆((front∪(P.filter (·≤100000000000000))).filter (fun r=>∀p∈Y,¬r∣p+1)) ∧
      q+1=2*(∏r∈S,r) ∧ 32*y∣(∏r∈S,r)-1 ∧ q∣65536^d+1:=
  subset h pm od yd clean (fun mem=>(not_le_of_gt high) (atCut q (box.lower mem))) box legal cover low

end FermatFixed8039RootSubset
#print axioms FermatFixed8039RootSubset.root_arithmetic
#print axioms FermatFixed8039RootSubset.window
