import FermatPrimitiveDivisorCount

/-! A prime index can be below the partner. At such an index the two
repeated prime divisors can be removed explicitly before applying the
denominator bound to the remaining squarefree part. -/
namespace FermatPrimeIndexWindow
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatK4CutoffPrimes
open FermatFixed8039Phase (y)
open FermatFixed8039BinaryBlocks (rank)
open FermatSymbolicMixedRoots (ranked)
open FermatWindowRankByPrefix FermatAdaptiveSeparation
open FermatActualExterior FermatOddSources FermatBand7933

private theorem missed {q d:ℕ} (bound:d<16^12) (test:(FermatK4RadixPower.run q 65536 12 d+1)%q≠0):
    ¬q∣65536^d+1:=by
  have eq:65536^d+1 ≡ FermatK4RadixPower.run q 65536 12 d+1 [MOD q]:=by
    apply Nat.ModEq.add_right 1
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow,FermatK4RadixPower.correct _ _ _ _ bound]
  exact fun dv=>test (Nat.mod_eq_zero_of_dvd ((eq.dvd_iff (dvd_refl q)).mp dv))

theorem prime_index {n m d W D:ℕ} (h:Branch n y m) (dm:d∣m) (dp:d.Prime) (od:Odd d)
    (zOnce:¬65537^2∣65536^d+1) (yOnce:¬y^2∣65536^d+1)
    (room:D+37≤16*d)
    (frac:∃N den:ℕ,0<den ∧ den≤2^D ∧ (∏p∈smallPrimes n y W,unit p)=ratio N den):
    ∃p∈ranked n y d,W<p:=by
  classical
  by_contra! cap
  let X:=65536^d+1
  have bin:X∣seed n:=by
    simpa only [X,seed,shift,Nat.add_comm (1:ℕ),pow_mul,show (2:ℕ)^16=65536 by decide] using layer h dm
  have ex:X∣2*n:=bin.trans (by
    rw [←total h.perfect]
    simpa only [seed,shift,Nat.add_comm (1:ℕ)] using dvd_prod_of_mem (FermatOddSources.shift n) (binary h))
  have no2:¬2∣X:=by
    have v:2∣65536^d:=dvd_pow (by decide : 2∣65536) dp.ne_zero
    change ¬2∣65536^d+1
    omega
  let exceptions:Finset ℕ:={65537,y}
  have info {p:ℕ} (pp:p.Prime) (pd:p∣X) (off:p∉exceptions):p∈ranked n y d:=by
    have nt:p≠2:=fun z=>no2 (z ▸ pd)
    have pz:p≠65537:=fun e=>off (e ▸ (by simp [exceptions]))
    have pn:=member h.perfect (binary h) pp nt (by simpa only [seed,shift,Nat.add_comm (1:ℕ)] using pd.trans bin)
    have om:p∈ordinary n {65537,y}:=mem_filter.mpr ⟨pn,off⟩
    have rm:p∈roots n y:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨om,fun c=>base_free h c (pd.trans bin)⟩,pd.trans bin⟩
    have zero:(65536:ZMod p)^d+1=0:=by simpa only [X,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff _ _).mpr pd
    have turn:(-(65536:ZMod p))^d=1:=by rw [od.neg_pow]; linear_combination -zero
    have diff:-(65536:ZMod p)≠1:=by
      intro eq
      have z:(65537:ZMod p)=0:=by
        convert (show (65536:ZMod p)+1=0 by linear_combination -eq) using 1
        norm_num
      have dv:p∣65537:=(ZMod.natCast_eq_zero_iff _ _).mp (by simpa only [Nat.cast_ofNat] using z)
      exact pz ((Nat.prime_dvd_prime_iff_eq pp ((h.repeats 65537).mp (by simp)).1).mp dv)
    let _ : Fact d.Prime:=⟨dp⟩
    exact mem_filter.mpr ⟨rm,orderOf_eq_prime turn diff⟩
  have sq:Squarefree X:=by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp square
    by_cases member:p∈exceptions
    · rcases mem_insert.mp member with eq|one
      · exact zOnce (by simpa only [←eq,pow_two] using square)
      · exact yOnce (by simpa only [←mem_singleton.mp one,pow_two] using square)
    have rm:= (mem_filter.mp (info pp ((dvd_mul_right p p).trans square) member)).1
    have om:= (mem_sdiff.mp (mem_filter.mp rm).1).1
    have nt:=(prime om).2
    have dv:p^2∣2*n:=by simpa only [pow_two] using square.trans ex
    have co:=((Nat.coprime_primes pp Nat.prime_two).mpr nt).pow_left 2
    exact (mem_filter.mp om).2 ((h.repeats p).mpr ⟨pp,nt,co.dvd_of_dvd_mul_left dv⟩)
  let A:=X.primeFactors.filter (fun p=>p∈exceptions)
  let B:=X.primeFactors.filter (fun p=>p∉exceptions)
  have ad:(∏p∈A,p)∣65537*y:=by
    apply prod_primes_dvd _ (fun p pm=>(Nat.prime_of_mem_primeFactors (mem_filter.mp pm).1).prime)
    intro p pm
    rcases mem_insert.mp (mem_filter.mp pm).2 with eq|one
    · exact eq ▸ dvd_mul_right _ _
    · exact mem_singleton.mp one ▸ dvd_mul_left _ _
  have membership {p:ℕ} (hp:p∈B):p∈ranked n y d:=
    info (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
      (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1) (mem_filter.mp hp).2
  have inc:B⊆smallPrimes n y W:=fun p hp=>mem_filter.mpr
    ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp (membership hp)).1).1).1,cap p (membership hp)⟩
  obtain ⟨N,den,positive,hi,eq⟩:=frac
  have nd:2∉smallPrimes n y W:=fun hp=>(prime (mem_filter.mp hp).1).2 rfl
  have bd:=FermatPrefixSourceDivisors.source_product h (filter_subset (·≤W) (ordinary n {65537,y}))
    (binary h) nd inc (fun p hp=>by simpa only [seed,EarlierPairArithmetic.FermatOddSources.shift,Nat.add_comm (1:ℕ)] using
      (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1).trans bin) positive eq
  have entire:(∏p∈A,p)*(∏p∈B,p)=X:=(prod_filter_mul_prod_filter_not X.primeFactors (fun p=>p∈exceptions) id).trans
    (Nat.prod_primeFactors_of_squarefree sq)
  have bound:X≤65536^d:=by
    calc X=(∏p∈A,p)*(∏p∈B,p):=entire.symm
         _≤(65537*y)*2^D:=Nat.mul_le_mul (Nat.le_of_dvd (by decide) ad) ((Nat.le_of_dvd positive bd).trans hi)
         _≤2^37*2^D:=Nat.mul_le_mul_right _ (by decide : 65537*y≤2^37)
         _=2^(D+37):=by rw [pow_add]; ac_rfl
         _≤2^(16*d):=Nat.pow_le_pow_right (by decide) room
         _=65536^d:=by rw [pow_mul]; rfl
  exact (Nat.not_succ_le_self _) bound

set_option maxRecDepth 10000 in
theorem period {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)):
    ∃p∈ranked n y 8039,10^40<p:=by
  have sz:FermatSmoothParityCount.count 133 9 7≤909:=by rw [FermatSmoothCountArithmetic.count_eq]; decide +kernel
  have frac:=FermatPrefixSourceDivisors.fraction (W:=10^40) h (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) sz
  exact prime_index h ((dvd_mul_right 8039 y).trans (FermatFixed8039BinaryBlocks.indices h bad)) (by norm_num1) (by decide)
    (missed (by decide) (by decide +kernel)) (missed (by decide) (by decide +kernel)) (by decide) frac

end FermatPrimeIndexWindow
#print axioms FermatPrimeIndexWindow.prime_index
#print axioms FermatPrimeIndexWindow.period
