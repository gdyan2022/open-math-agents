import FermatFixed8039FixedPhase
import CommonSupplierRows

/-! Both odd halves are squarefree and coprime to all other component
shifts. Their ordinary prime divisors lie in explicit, sparse residue
classes. The order and exclusive-source lemmas come from CommonSupplierRows. -/
namespace FermatFixed8039Rows
open Finset FermatK4MultiplierWindow FermatFixed8039Phase FermatFixed8039Higher
open FermatActualExterior FermatBand7933 FermatOddSources FermatSquarefreeRow7933

private theorem own {n x:ℕ} (p:x.Prime) (sq:x^2∣n) (nz:n≠0) : ¬x∣shift n x:=by
  have two:2 ≤ n.factorization x:=(p.pow_dvd_iff_le_factorization nz).mp sq
  have power:=dvd_pow_self x (by omega : n.factorization x≠0)
  exact fun d=>p.not_dvd_one ((Nat.dvd_add_left power).mp d)

def Good (n x M:ℕ) : Prop :=
  let T:=half n x
  Odd T ∧ Squarefree T ∧ shift n x=2*(∏p∈T.primeFactors,p) ∧
  (∀p∈T.primeFactors,p∈FermatBinaryPartition.outside n y ∧ M∣p-1) ∧
  (∀v∈n.primeFactors,v≠x → T.Coprime (shift n v))

private theorem row {n m x j:ℕ} (h:Branch n y m) (rep:x∈({65537,y}:Finset ℕ))
    (xr:x≡1 [MOD 4]) (hi:10 ≤ j) (dj:2^j∣n.factorization x)
    (offY:¬y∣shift n x) (offZ:¬65537∣shift n x) : Good n x (3*2^(j+1)):=by
  let T:=half n x
  obtain ⟨xp,x2,xsq⟩:=(h.repeats x).mp rep
  have xn:=Nat.mem_primeFactors.mpr ⟨xp,(dvd_pow_self x (by decide : 2≠0)).trans xsq,h.perfect.2.ne'⟩
  have m4:x^(n.factorization x)≡1 [MOD 4]:=by simpa only [one_pow] using xr.pow (n.factorization x)
  change x^(n.factorization x)%4=1%4 at m4
  have form:shift n x=2*T:=by unfold T half shift; omega
  have odd:Odd T:=by apply Nat.odd_iff.mpr; unfold T half shift; omega
  have td:T∣shift n x:=form ▸ dvd_mul_left T 2
  have floor:∀q∈({65537,y}:Finset ℕ),25000 ≤ q:=by decide
  obtain ⟨_,gap,res⟩:=FermatTwoEven7933.ordinary_data h.perfect h.repeats floor h.known h.gap
  have parts {p:ℕ} (pp:p.Prime) (dp:p∣T) : p∈FermatBinaryPartition.outside n y ∧ 3*2^(j+1)∣p-1:=by
    have nt:p≠2:=by rintro rfl; exact odd.not_two_dvd_nat dp
    have hit:=dp.trans td
    have ord:p∈ordinary n {65537,y}:=mem_filter.mpr ⟨member h.perfect xn pp nt hit,by
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun e=>offZ (e ▸ hit),fun e=>offY (e ▸ hit)⟩⟩
    have d:=dyadic pp nt dj hit
    have below:2048∣p-1:=(pow_dvd_pow 2 (show 11 ≤ j+1 by omega)).trans d
    have coreOff:p∉core:=fun pm=>(show ∀r∈core,¬2048∣r-1 by decide +kernel) p pm below
    have high:49468 ≤ p:=by by_contra! small; exact coreOff (gap p ord small)
    have rr:=res p ord high
    exact ⟨mem_sdiff.mpr ⟨ord,coreOff⟩,((by decide : Nat.Coprime 3 2).pow_right _).mul_dvd_of_dvd_of_dvd (by omega) d⟩
  have free:Squarefree T:=by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp sq
    have mem: p∈ordinary n {65537,y}:=(mem_sdiff.mp (parts pp ((dvd_mul_right p p).trans sq)).1).1
    have all: p*p∣2*n:=(sq.trans td).trans ((total h.perfect) ▸ dvd_prod_of_mem (shift n) xn)
    rw [←pow_two] at all
    have cop:=((Nat.coprime_primes pp Nat.prime_two).mpr (prime mem).2).pow_left 2
    exact (mem_filter.mp mem).2 ((h.repeats p).mpr ⟨pp,(prime mem).2,cop.dvd_of_dvd_mul_left all⟩)
  have nonzero:T≠0:=by intro z; exact odd.not_two_dvd_nat (z ▸ dvd_zero 2)
  have ex:=FermatRowExclusive7933.exclusive h.perfect h.repeats xn nonzero td (by
    intro p hp
    exact (mem_sdiff.mp (parts (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).1).1)
  have product:shift n x=2*∏p∈T.primeFactors,p:=by rw [Nat.prod_primeFactors_of_squarefree free]; exact form
  exact ⟨odd,free,product,
    fun p hp=>parts (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp),ex⟩

theorem rows {n m:ℕ} (h:Branch n y m) : Good n y 393216 ∧ Good n 65537 6144:=by
  have q:=(h.repeats y).mp (by simp)
  have z:=(h.repeats 65537).mp (by simp)
  constructor
  · apply row (j:=16) h (by simp) (by decide) (by decide) (partner_phase h)
    · exact own q.1 q.2.2 h.perfect.2.ne'
    · simpa only [shift,add_comm (1:ℕ)] using FermatFixed8039Cross.no_fixed h
  · apply row (j:=10) h (by simp) (by decide) (by decide) (fixed_phase h)
    · simpa only [shift,add_comm (1:ℕ)] using FermatFixed8039Cross.no_partner h
    · exact own z.1 z.2.2 h.perfect.2.ne'

theorem fixed_refined {n m:ℕ} (h:Branch n y m) : Good n 65537 49152:=by
  have z:=(h.repeats 65537).mp (by simp)
  apply row (j:=13) h (by simp) (by decide) (by decide) (FermatFixed8039FixedPhase.phases h).1
  · simpa only [shift,add_comm (1:ℕ)] using FermatFixed8039Cross.no_partner h
  · exact own z.1 z.2.2 h.perfect.2.ne'

end FermatFixed8039Rows
#print axioms FermatFixed8039Rows.rows
#print axioms FermatFixed8039Rows.fixed_refined
