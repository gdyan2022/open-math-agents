import FermatFixed8039Cross
import BinaryRadicalCriterion

/-! Incoming valuations at the two fixed repeated primes. Their own and
cross rows contribute zero. For a nonsquarefree seed, its partner valuation
is one more than that of the multiplier. -/
namespace FermatFixed8039Incoming
open Finset FermatFixed8039Phase FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open FermatActualExterior FermatOddSources

def supplies (n q:ℕ):ℕ:=∑p∈ordinary n {65537,y},(p+1).factorization q

private theorem self_free {n p:ℕ} (pr:p.Prime) (dv:p^2∣n) (nz:n≠0):¬p∣shift n p:=by
  have ge:2 ≤ n.factorization p:=(pr.pow_dvd_iff_le_factorization nz).mp dv
  exact fun h=>pr.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self p (by omega : n.factorization p≠0))).mp h)

private theorem incoming {n m q:ℕ} (h:Branch n y m) (qp:q.Prime) (q2:q≠2)
    (fy:¬q∣shift n y) (fz:¬q∣shift n 65537) :
    n.factorization q=(seed n).factorization q+supplies n q:=by
  let P:=ordinary n {65537,y}
  let V:=fun p:ℕ=>(shift n p).factorization q
  have budget:=LTS1052S4E.source_budget h.perfect (Nat.dvd_of_mem_primeFactors (binary h)) qp q2
  rw [←Nat.factorization_def n Nat.prime_two] at budget
  have restrict:(∑p∈P,V p)=∑p∈n.primeFactors.erase 2,V p:=by
    apply sum_subset (filter_subset _ _)
    intro p mp off
    have ex:p∈({65537,y}:Finset ℕ):=by
      by_contra no
      exact off (mem_filter.mpr ⟨mp,no⟩)
    rcases mem_insert.mp ex with eq|eq
    · subst p
      exact Nat.factorization_eq_zero_of_not_dvd fz
    · have e:=mem_singleton.mp eq
      subst p
      exact Nat.factorization_eq_zero_of_not_dvd fy
  change n.factorization q=(seed n).factorization q+∑p∈n.primeFactors.erase 2,V p at budget
  rw [←restrict] at budget
  rw [budget]
  congr 1
  apply sum_congr rfl
  intro p mp
  have facts:=mem_filter.mp mp
  have ny:p≠y:=fun eq=>facts.2 (by simp [eq])
  have nz:p≠65537:=fun eq=>facts.2 (by simp [eq])
  have pv:=simple h (mem_of_mem_erase facts.1) (ne_of_mem_erase facts.1) ny nz
  simp only [V,shift,pv,pow_one,add_comm (1:ℕ)]

theorem both {n m:ℕ} (h:Branch n y m) :
    n.factorization y=(seed n).factorization y+supplies n y ∧
    n.factorization 65537=1+supplies n 65537:=by
  have yr:=(h.repeats y).mp (by simp)
  have zr:=(h.repeats 65537).mp (by simp)
  refine ⟨incoming h yr.1 yr.2.1 (self_free yr.1 yr.2.2 h.perfect.2.ne')
    (by simpa only [shift,add_comm (1:ℕ)] using FermatFixed8039Cross.no_partner h),?_⟩
  rw [←FermatBinaryPartitionExact.fixed h]
  exact incoming h zr.1 zr.2.1 (by simpa only [shift,add_comm (1:ℕ)] using FermatFixed8039Cross.no_fixed h)
    (self_free zr.1 zr.2.2 h.perfect.2.ne')

theorem partner {n m:ℕ} (h:Branch n y m) (root:y∣seed n) :
    n.factorization y=1+m.factorization y+supplies n y:=by
  have yp:=((h.repeats y).mp (by simp)).1
  have val:=FermatBinaryRadical.valuation h yp root
  have eq:(n.factorization 2).factorization y=m.factorization y:=by
    rw [h.exponent,Nat.factorization_mul (by decide : (16:ℕ)≠0) h.odd.pos.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬y∣16),zero_add]
  rw [eq] at val
  rw [←val]
  exact (both h).1

theorem ordinary_parent {n m q:ℕ} (h:Branch n y m) (qm:q∈ordinary n {65537,y})
    (binaryOff:¬q∣seed n) (yOff:¬q∣shift n y) (zOff:¬q∣shift n 65537) :
    ∃!p:ℕ,p∈ordinary n {65537,y} ∧ q∣p+1 := by
  have qf:=mem_of_mem_erase (mem_filter.mp qm).1
  have qd:=Nat.dvd_of_mem_primeFactors qf
  have qp:=Nat.prime_of_mem_primeFactors qf
  have div:q∣∏p∈n.primeFactors,shift n p:=(total h.perfect) ▸ dvd_mul_of_dvd_right qd 2
  obtain ⟨p,pf,pd⟩:=(Prime.dvd_finsetProd_iff qp.prime (shift n)).mp div
  have p2:p≠2:=by rintro rfl; exact binaryOff (by simpa only [seed,shift,add_comm (1:ℕ)] using pd)
  have py:p≠y:=by rintro rfl; exact yOff pd
  have pz:p≠65537:=by rintro rfl; exact zOff pd
  have po:p∈ordinary n {65537,y}:=mem_filter.mpr ⟨mem_erase.mpr ⟨p2,pf⟩,by simp [py,pz]⟩
  have sim {t:ℕ} (tm:t∈ordinary n {65537,y}):n.factorization t=1:=by
    have parts:=mem_filter.mp tm
    exact simple h (mem_of_mem_erase parts.1) (ne_of_mem_erase parts.1)
      (fun eq=>parts.2 (by simp [eq])) (fun eq=>parts.2 (by simp [eq]))
  refine ⟨p,⟨po,by simpa only [shift,sim po,pow_one,add_comm (1:ℕ)] using pd⟩,?_⟩
  intro s hs
  exact unique h.perfect qp (prime qm).2 (sim qm) (mem_of_mem_erase (mem_filter.mp hs.1).1) pf
    (by simpa only [shift,sim hs.1,pow_one,add_comm (1:ℕ)] using hs.2) pd

end FermatFixed8039Incoming
#print axioms FermatFixed8039Incoming.both
#print axioms FermatFixed8039Incoming.partner
#print axioms FermatFixed8039Incoming.ordinary_parent
