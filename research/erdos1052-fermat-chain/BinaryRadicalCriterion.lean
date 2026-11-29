import LowBinaryRankBounds
import Mathlib.RingTheory.Radical.NatInt

/-! Every prime of the low-index binary component has one more copy
in that component than in its exponent. This determines the entire
repeated part from a gcd, without factoring the binary component. -/
namespace FermatBinaryRadical
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition

private theorem lifting_lower {p a b:ℕ} (hp:p.Prime) (gt:2<p) (az:a≠0) (off:¬p∣b)
    (hit:p∣b^a+1) : 1+a.factorization p≤(b^a+1).factorization p := by
  let _ : Fact p.Prime:=⟨hp⟩
  let k:=a.factorization p
  let v:=a/p^k
  have split:v*p^k=a:=by simpa only [Nat.mul_comm] using Nat.ordProj_mul_ordCompl_eq_self a p
  have voff:¬p∣v:=Nat.not_dvd_ordCompl hp az
  have frob (x:ZMod p) (e:ℕ): x^(p^e)=x:=by
    induction e with
    | zero => simp
    | succ e ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
  have primitive:p∣b^v+1:=by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have zero:(((b^a+1:ℕ):ZMod p))=0:=(ZMod.natCast_eq_zero_iff _ _).mpr hit
    rw [←split] at zero
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,pow_mul,frob] using zero
  have first:=hp.factorization_pos_of_dvd (by positivity : b^v+1≠0) primitive
  have odd:=hp.odd_of_ne_two (by omega)
  have lte:=padicValNat.pow_add_pow odd primitive (fun d=>off (hp.dvd_of_dvd_pow d)) (odd.pow (n:=k))
  rw [←Nat.factorization_def _ hp,←Nat.factorization_def _ hp,←Nat.factorization_def _ hp] at lte
  have val:(b^a+1).factorization p=(b^v+1).factorization p+k:=by
    simpa only [one_pow,←pow_mul,split,Nat.factorization_pow_self hp] using lte
  rw [val]
  exact Nat.add_le_add_right first _

theorem valuation {n y m p:ℕ} (h:Branch n y m) (hp:p.Prime) (dvd:p∣seed n) :
    (seed n).factorization p=1+(n.factorization 2).factorization p := by
  let a:=n.factorization 2
  have exp:=h.exponent
  have pos:0<a:=by dsimp [a]; have :=h.odd.pos; omega
  have two:¬2∣seed n:=by
    unfold seed
    have even:=dvd_pow_self 2 pos.ne'
    change 2∣2^n.factorization 2 at even
    omega
  have off:¬p∣2:=by
    intro d
    exact two (((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp d) ▸ dvd)
  have nt:p≠2:=fun e=>two (e ▸ dvd)
  have gt:2<p:=by have :=hp.two_le; omega
  have lo:=lifting_lower (a:=a) hp gt pos.ne' off dvd
  change 1+a.factorization p≤(seed n).factorization p at lo
  by_cases small:(seed n).factorization p≤1
  · change (seed n).factorization p=1+a.factorization p
    omega
  have sq:= (hp.pow_dvd_iff_le_factorization (by unfold seed; positivity : seed n≠0)).mpr (by omega : 2≤(seed n).factorization p)
  have sd:seed n∣2*n:=by
    rw [←EarlierPairArithmetic.FermatOddSources.total h.perfect]
    simpa only [seed,EarlierPairArithmetic.FermatOddSources.shift,add_comm]
      using dvd_prod_of_mem (EarlierPairArithmetic.FermatOddSources.shift n) (binary h)
  have sqn:p^2∣n := ((hp.coprime_iff_not_dvd.mpr off).pow_left 2).dvd_of_dvd_mul_left (sq.trans sd)
  have mem: p∈({65537,y}:Finset ℕ):=(h.repeats p).mpr ⟨hp,by omega,sqn⟩
  simp only [mem_insert,mem_singleton] at mem
  have yl:=h.lower
  have yh:=h.upper
  have pl:40423≤p:=by rcases mem with v|v <;> omega
  have ph:p<17000000:=by rcases mem with v|v <;> omega
  have res:=FermatExceptionalBase.binary_residue hp (by omega) (by simpa only [seed,exp] using dvd)
  exact FermatBinaryRamification.valuation (a:=a) hp gt pos.ne' off (FermatBinaryLiftTable.window pl ph res) dvd

theorem radical_product {n y m:ℕ} (h:Branch n y m) :
    seed n = UniqueFactorizationMonoid.radical (seed n) * (n.factorization 2).gcd (seed n) := by
  let D:=seed n
  let a:=n.factorization 2
  let g:=a.gcd D
  have az:a≠0:=by have :=h.exponent; have :=h.odd.pos; dsimp [a]; omega
  have dz:D≠0:=by unfold D seed; positivity
  have gd:g∣D:=Nat.gcd_dvd_right _ _
  have gn:g≠0:= (Nat.pos_of_dvd_of_pos gd dz.bot_lt).ne'
  have cover:g.primeFactors⊆D.primeFactors:=Nat.primeFactors_mono gd dz
  have rebuild:g=∏p∈D.primeFactors,p^g.factorization p:=calc
    _=∏p∈g.primeFactors,p^g.factorization p:=Nat.prod_primeFactors_pow_factorization gn
    _=_:=prod_subset cover (fun p _ no=>by
      have z:g.factorization p=0:=Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using no)
      rw [z,pow_zero])
  change D=UniqueFactorizationMonoid.radical D*g
  rw [Nat.radical_eq_prod_primeFactors, rebuild, ←prod_mul_distrib]
  apply (Nat.prod_primeFactors_pow_factorization dz).trans
  apply prod_congr rfl
  intro p pm
  have val:=valuation h (Nat.prime_of_mem_primeFactors pm) (Nat.dvd_of_mem_primeFactors pm)
  change D.factorization p=1+a.factorization p at val
  have vg:g.factorization p=a.factorization p:=by
    change (a.gcd D).factorization p=_
    rw [Nat.factorization_gcd az dz]
    change min (a.factorization p) (D.factorization p)=_
    exact min_eq_left (by omega)
  rw [vg,val,pow_add,pow_one]

theorem squarefree_iff {n y m:ℕ} (h:Branch n y m) :
    Squarefree (seed n) ↔ (n.factorization 2).Coprime (seed n) := by
  let a:=n.factorization 2
  let D:=seed n
  have az:a≠0:=by have :=h.exponent; have :=h.odd.pos; dsimp [a]; omega
  have dz:D≠0:=by unfold D seed; positivity
  change Squarefree D ↔ a.Coprime D
  rw [Nat.squarefree_iff_factorization_le_one dz]
  constructor
  · intro small
    apply Nat.coprime_of_dvd
    intro p pp pa pd
    have v:=valuation h pp pd
    change D.factorization p=1+a.factorization p at v
    have :=pp.factorization_pos_of_dvd az pa
    have :=small p
    omega
  · intro cop p
    by_cases pm:p∈D.primeFactors
    · have pp:=Nat.prime_of_mem_primeFactors pm
      have pd:=Nat.dvd_of_mem_primeFactors pm
      have nz:¬p∣a:=fun yes=>pp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd yes pd)
      have val:=valuation h pp pd
      change D.factorization p=1+a.factorization p at val
      rw [val,Nat.factorization_eq_zero_of_not_dvd nz]
    · have z:D.factorization p=0:=Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using pm)
      omega

end FermatBinaryRadical
