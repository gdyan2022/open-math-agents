import FermatPrefixSourceDivisors
import FermatSymbolicMixedRoots

/-! At every sufficiently large index dividing the odd multiplier, the
primitive cyclotomic part supplies a large ordinary prime of that exact order. -/
namespace FermatPrimitiveSourceWindow
open Finset Polynomial FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open FermatSymbolicCyclotomicPair (value)
open FermatSymbolicMixedRoots (ranked signed_order)
open FermatWindowRankByPrefix FermatAdaptiveSeparation
open FermatFixed8039Phase (y)
open FermatActualExterior FermatOddSources FermatBand7933
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4 (double_cyclo_dvd cyclo_order exceptional_once)

abbrev eligible (d:ℕ) : Prop :=
  y<2*d ∨ (FermatFixed8039BinaryBlocks.rank y≠d ∧ FermatFixed8039BinaryBlocks.rank 65537≠d)

theorem layer_at {n m d W D:ℕ} (h:Branch n y m) (dm:d∣m) (dp:0<d) (good:eligible d)
    (cap:∀p∈ranked n y d,p≤W)
    (frac:∃N den:ℕ,0<den ∧ den≤2^D ∧ (∏p∈smallPrimes n y W,unit p)=ratio N den):
    value 65536 (2*d)≤(2*d)*2^D:=by
  classical
  let V:=value 65536 (2*d)
  have od:Odd d:=Nat.not_even_iff_odd.mp (fun ev=>h.odd.not_two_dvd_nat (ev.two_dvd.trans dm))
  have div:V∣65536^d+1:=double_cyclo_dvd dp (by decide)
  have bin:V∣seed n:=div.trans (by
    simpa only [seed,shift,Nat.add_comm (1:ℕ),pow_mul,show (2:ℕ)^16=65536 by decide] using layer h dm)
  have nz:V≠0:=fun z=>Nat.succ_ne_zero _ (zero_dvd_iff.mp (show 0∣65536^d+1 from z ▸ div))
  have no2:¬2∣V:=by
    intro two
    have v:=two.trans div
    have base:2∣65536^d:=dvd_pow (by decide : 2∣65536) dp.ne'
    omega
  have info (p:ℕ) (pp:p.Prime) (pd:p∣V) (off:¬p∣2*d):p∈ranked n y d:=by
    have root:=pd.trans div
    have nt:p≠2:=fun eq=>no2 (eq ▸ pd)
    have free:¬p∣65536:=fun f=>pp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow f dp.ne')).mpr root)
    have ord:=cyclo_order pp (by positivity : 2*d≠0) pd
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ pp).mpr (Or.inr off)] at ord
    let _ : Fact p.Prime:=⟨pp⟩
    have ne:(65536:ZMod p)≠0:=by exact fun e=>free ((ZMod.natCast_eq_zero_iff 65536 p).mp e)
    have lower:=ZMod.orderOf_dvd_card_sub_one ne
    change orderOf ((65536:ℕ):ZMod p)∣p-1 at lower
    rw [ord] at lower
    have pr:=pp.two_le
    have lo:=Nat.le_of_dvd (by omega : 0<p-1) lower
    have phase:FermatFixed8039BinaryBlocks.rank p=d:=signed_order od root ord
    have exceptional:p≠y ∧ p≠65537:=by
      rcases good with big|phases
      · have zy:65537<y:=by decide
        exact ⟨by omega,by omega⟩
      · exact ⟨fun eq=>phases.1 (eq ▸ phase),fun eq=>phases.2 (eq ▸ phase)⟩
    obtain ⟨py,pz⟩:=exceptional
    have mem:=member h.perfect (FermatK4CutoffPrimes.binary h) pp nt
      (by simpa only [seed,shift,add_comm (1:ℕ)] using pd.trans bin)
    have om:p∈ordinary n {65537,y}:=mem_filter.mpr ⟨mem,by simp [pz,py]⟩
    have rm:p∈roots n y:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨om,fun hc=>base_free h hc (pd.trans bin)⟩,pd.trans bin⟩
    exact mem_filter.mpr ⟨rm,phase⟩
  have sf:Squarefree V:=by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp square
    have pd:p∣V:=(dvd_mul_right p p).trans square
    have nt:p≠2:=fun eq=>no2 (eq ▸ pd)
    by_cases off:p∣2*d
    · have bound:=exceptional_once (by decide : 1<65536) (by positivity : 0<2*d) pp (pp.odd_of_ne_two nt) off pd
      change V.factorization p≤1 at bound
      have low:2≤V.factorization p:=(pp.pow_dvd_iff_le_factorization nz).mp (by simpa only [pow_two] using square)
      omega
    · have om: p∈ordinary n {65537,y}:=(mem_sdiff.mp (mem_filter.mp (mem_filter.mp (info p pp pd off)).1).1).1
      have seedDiv:seed n∣2*n:=by
        rw [←total h.perfect]
        simpa only [seed,shift,Nat.add_comm (1:ℕ)] using dvd_prod_of_mem (FermatOddSources.shift n) (FermatK4CutoffPrimes.binary h)
      have square2:p^2∣2*n:=by simpa only [pow_two] using square.trans (bin.trans seedDiv)
      have cp:=((Nat.coprime_primes pp Nat.prime_two).mpr nt).pow_left 2
      exact (mem_filter.mp om).2 ((h.repeats p).mpr ⟨pp,nt,cp.dvd_of_dvd_mul_left square2⟩)
  let A:=V.primeFactors.filter (fun p=>p∣2*d)
  let B:=V.primeFactors.filter (fun p=>¬p∣2*d)
  have ad:(∏p∈A,p)∣2*d:=Finset.prod_primes_dvd _ (fun p hp=>(Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).prime)
    (fun p hp=>(mem_filter.mp hp).2)
  have membership {p:ℕ} (hp:p∈B):p∈ranked n y d:=by
    obtain ⟨pf,off⟩:=mem_filter.mp hp
    exact info p (Nat.prime_of_mem_primeFactors pf) (Nat.dvd_of_mem_primeFactors pf) off
  have inc:B⊆smallPrimes n y W:=fun p hp=>mem_filter.mpr
    ⟨(mem_sdiff.mp (mem_filter.mp (mem_filter.mp (membership hp)).1).1).1,cap p (membership hp)⟩
  have nd:2∉smallPrimes n y W:=fun hp=>(prime (mem_filter.mp hp).1).2 rfl
  obtain ⟨N,den,positive,bound,eq⟩:=frac
  have bd:=FermatPrefixSourceDivisors.source_product h (filter_subset (·≤W) (ordinary n {65537,y}))
    (FermatK4CutoffPrimes.binary h) nd inc (fun p hp=>by simpa only [seed,EarlierPairArithmetic.FermatOddSources.shift,Nat.add_comm (1:ℕ)] using
      (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1).trans bin) positive eq
  have entire:(∏p∈A,p)*(∏p∈B,p)=V:=(prod_filter_mul_prod_filter_not V.primeFactors (fun p=>p∣2*d) id).trans
    (Nat.prod_primeFactors_of_squarefree sf)
  change V≤(2*d)*2^D
  rw [←entire]
  exact Nat.mul_le_mul (Nat.le_of_dvd (by positivity) ad) ((Nat.le_of_dvd positive bd).trans bound)

theorem layer_bound {n m d W D:ℕ} (h:Branch n y m) (dm:d∣m) (big:y<2*d)
    (cap:∀p∈ranked n y d,p≤W)
    (frac:∃N den:ℕ,0<den ∧ den≤2^D ∧ (∏p∈smallPrimes n y W,unit p)=ratio N den):
    value 65536 (2*d)≤(2*d)*2^D:=by
  have pos:0<y:=by decide
  exact layer_at h dm (by omega) (Or.inl big) cap frac

set_option exponentiation.threshold 16000 in
theorem primitive_at {n m d W D C:ℕ} (h:Branch n y m) (dm:d∣m) (dp:0<d) (good:eligible d) (idx:2*d≤2^C)
    (room:D+C≤15999*((2*d).totient/1000))
    (frac:∃N den:ℕ,0<den ∧ den≤2^D ∧ (∏p∈smallPrimes n y W,unit p)=ratio N den):
    ∃p∈ranked n y d,W<p:=by
  by_contra! small
  have bound:=layer_at h dm dp good small frac
  have topIndex:1<2*d:=by omega
  have top:=sub_one_pow_totient_lt_natAbs_cyclotomic_eval (n:=2*d) (q:=65536) topIndex (by decide)
  change 65535^(2*d).totient<value 65536 (2*d) at top
  let f:=(2*d).totient
  have enough:(2*d)*2^D≤65535^f:=by
    calc (2*d)*2^D≤2^C*2^D:=Nat.mul_le_mul_right _ idx
         _=2^(D+C):=by rw [pow_add]; ac_rfl
         _≤2^(15999*(f/1000)):=Nat.pow_le_pow_right (by decide) room
         _=(2^15999)^(f/1000):=pow_mul _ _ _
         _≤(65535^1000)^(f/1000):=Nat.pow_le_pow_left (by decide +kernel : (2:ℕ)^15999≤65535^1000) _
         _=65535^(1000*(f/1000)):=(pow_mul _ _ _).symm
         _≤65535^f:=Nat.pow_le_pow_right (by decide) (Nat.mul_div_le f 1000)
  exact (not_lt_of_ge (bound.trans enough)) top
theorem primitive {n m d W D C:ℕ} (h:Branch n y m) (dm:d∣m) (big:y<2*d) (idx:2*d≤2^C)
    (room:D+C≤15999*((2*d).totient/1000))
    (frac:∃N den:ℕ,0<den ∧ den≤2^D ∧ (∏p∈smallPrimes n y W,unit p)=ratio N den):
    ∃p∈ranked n y d,W<p:=by
  have pos:0<y:=by decide
  exact primitive_at h dm (by omega) (Or.inl big) idx room frac

end FermatPrimitiveSourceWindow
#print axioms FermatPrimitiveSourceWindow.layer_at
#print axioms FermatPrimitiveSourceWindow.primitive_at
#print axioms FermatPrimitiveSourceWindow.layer_bound
#print axioms FermatPrimitiveSourceWindow.primitive
