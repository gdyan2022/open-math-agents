import FermatFixed8039Rows
import BinaryPartnerPeriodStructure
import BinaryModularPower

/-! At each of the two prime indices 8039 and 1543489, the binary seed
must have at least two ordinary prime factors with that precise order for
base -65536. Removing 65537, and also the partner at index 8039, leaves a
squarefree integer whose successor is divisible by a forbidden small prime.
All computations use residues modulo a multiple of the removed factor. -/
namespace FermatFixed8039BinaryBlocks
open Finset FermatFixed8039Phase FermatK4MultiplierWindow FermatK4CutoffPrimes
open FermatBinaryPartition FermatBand7933 FermatOddSources FermatActualExterior

def mask:ℕ:=2*65537*y
noncomputable def rank (p:ℕ):ℕ:=orderOf (-(65536:ZMod p))
noncomputable def pool (n d:ℕ):Finset ℕ:=by
  classical
  exact (roots n y).filter (fun p=>rank p=d)

private theorem residue {a d c r:ℕ} (ap:a≠0) (exp:d<16^12)
    (check:FermatK4RadixPower.run (a*(mask*r)) 65536 12 d+1 ≡ a*c [MOD a*(mask*r)]) :
    a*((65536^d+1)/a)=65536^d+1 ∧ (65536^d+1)/a ≡ c [MOD mask*r]:=by
  have pow:65536^d ≡ FermatK4RadixPower.run (a*(mask*r)) 65536 12 d [MOD a*(mask*r)]:=by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow,FermatK4RadixPower.correct _ _ _ _ exp]
  have cong:65536^d+1 ≡ a*c [MOD a*(mask*r)]:=(pow.add_right 1).trans check
  have dv:a∣65536^d+1:=(cong.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
  have eq:=Nat.mul_div_cancel' dv
  refine ⟨eq,Nat.ModEq.mul_left_cancel' ap ?_⟩
  rwa [eq]

private theorem doubled {n m d a c r:ℕ} (h:Branch n y m) (dm:d∣m)
    (dp:d.Prime) (od:Odd d) (d4:4 ≤ d) (an:a≠0)
    (low:a*17000000 ≤ 65536^4) (rp:r.Prime) (r2:r≠2) (rsmall:r<40423)
    (miss:r∉core) (cc:c.Coprime mask) (rd:r∣c+1) (exp:d<16^12)
    (check:FermatK4RadixPower.run (a*(mask*r)) 65536 12 d+1 ≡ a*c [MOD a*(mask*r)]) :
    2 ≤ (pool n d).card:=by
  classical
  let Q:=(65536^d+1)/a
  obtain ⟨shape,cong⟩:=residue an exp check
  change a*Q=65536^d+1 at shape
  change Q ≡ c [MOD mask*r] at cong
  have large:17000000 ≤ Q:=by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero an)
    rw [shape]
    exact low.trans ((Nat.pow_le_pow_right (by decide : 0 < 65536) d4).trans (Nat.le_succ _))
  have nz:Q≠0:=by omega
  have localDv:Q∣65536^d+1:=shape ▸ dvd_mul_left Q a
  have binDiv:65536^d+1∣seed n:=by
    simpa only [seed,shift,add_comm (1:ℕ),pow_mul,show (2:ℕ)^16=65536 by decide] using layer h dm
  have cop:Q.Coprime mask:=(cong.of_dvd (dvd_mul_right _ _)).gcd_eq.trans cc
  have off {p:ℕ} (pp:p.Prime) (pd:p∣Q) (md:p∣mask):False:=
    pp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd pd md)
  have primeData {p:ℕ} (pp:p.Prime) (pd:p∣Q) : p∈pool n d:=by
    let _ : Fact d.Prime:=⟨dp⟩
    have nt:p≠2:=fun e=>off pp pd (e ▸ (by decide : 2∣mask))
    have ny:p≠y:=fun e=>off pp pd (e ▸ (by decide : y∣mask))
    have nzp:p≠65537:=fun e=>off pp pd (e ▸ (by decide : 65537∣mask))
    have hit:=pd.trans (localDv.trans binDiv)
    have memberN:=member h.perfect (binary h) pp nt (by simpa only [seed,shift,add_comm] using hit)
    have ordinaryP:p∈ordinary n {65537,y}:=mem_filter.mpr ⟨memberN,by simp [ny,nzp]⟩
    have outsideP:p∈roots n y:=mem_filter.mpr ⟨mem_sdiff.mpr ⟨ordinaryP,fun m=>base_free h m hit⟩,hit⟩
    have zero:((65536:ZMod p)^d+1)=0:=by
      simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
        (ZMod.natCast_eq_zero_iff _ _).mpr (pd.trans localDv)
    have plus:(-(65536:ZMod p))^d=1:=by rw [od.neg_pow]; linear_combination -zero
    have diff:-(65536:ZMod p)≠1:=by
      intro eq
      have z:(65537:ZMod p)=0:=by
        convert (show (65536:ZMod p)+1=0 by linear_combination -eq) using 1
        norm_num
      have got:p∣65537:=(ZMod.natCast_eq_zero_iff _ _).mp (by simpa only [Nat.cast_ofNat] using z)
      exact off pp pd (got.trans (by decide : 65537∣mask))
    exact mem_filter.mpr ⟨outsideP,orderOf_eq_prime plus diff⟩
  have sd:seed n∣2*n:=by
    rw [←total h.perfect]
    simpa only [seed,shift,add_comm] using dvd_prod_of_mem (shift n) (binary h)
  have free:Squarefree Q:=by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p pp sq
    have pm:=(mem_filter.mp (primeData pp ((dvd_mul_right p p).trans sq))).1
    have om:p∈ordinary n {65537,y}:=(mem_sdiff.mp (mem_filter.mp pm).1).1
    have nt:=(prime om).2
    have all:p^2∣2*n:=by simpa only [pow_two] using sq.trans (localDv.trans (binDiv.trans sd))
    have cop2:=((Nat.coprime_primes pp Nat.prime_two).mpr nt).pow_left 2
    exact (mem_filter.mp om).2 ((h.repeats p).mpr ⟨pp,nt,cop2.dvd_of_dvd_mul_left all⟩)
  have notPrime:¬Q.Prime:=by
    intro qp
    have rr:r∣Q+1:=((cong.add_right 1).dvd_iff (dvd_mul_left r mask)).mpr rd
    exact shifted h qp large (by simpa only [pow_mul,show (2:ℕ)^16=65536 by decide] using localDv)
      rp r2 rsmall miss rr dm
  have card:2 ≤ Q.primeFactors.card:=by
    by_contra! lowCard
    obtain ⟨p,pp,pd⟩:=Nat.exists_prime_and_dvd (by omega : Q≠1)
    have pos:=Finset.card_pos.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨pp,pd,nz⟩⟩
    obtain ⟨t,eq⟩:=Finset.card_eq_one.mp (by omega : Q.primeFactors.card=1)
    have tm:t∈Q.primeFactors:=eq ▸ mem_singleton_self _
    have product:=Nat.prod_primeFactors_of_squarefree free
    rw [eq,prod_singleton] at product
    exact notPrime (product ▸ Nat.prime_of_mem_primeFactors tm)
  exact card.trans (card_le_card (fun _ pm=>primeData (Nat.prime_of_mem_primeFactors pm) (Nat.dvd_of_mem_primeFactors pm)))

theorem indices {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) : 8039*y∣m:=by
  obtain ⟨_,em,lo,_,fits,_⟩:=FermatGlobalPartnerPeriod.constraints h bad
  let e:=FermatGlobalPartnerPeriod.period y
  change y*e∣m at em
  change 193 ≤ e at lo
  change 192*e∣192*8039 at fits
  have dvd:e∣8039:=(Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 192) fits)
  rcases (Nat.dvd_prime (by norm_num1 : Nat.Prime 8039)).mp dvd with eq|eq
  · omega
  · simpa only [eq,Nat.mul_comm] using em

theorem blocks {n m:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) :
    2 ≤ (pool n 8039).card ∧ 2 ≤ (pool n y).card:=by
  have mul:=indices h bad
  constructor
  · apply doubled (a:=101155638593) (c:=2075556095537673) (r:=11903)
      (dp:=by norm_num1) (rp:=by norm_num1) h ((dvd_mul_right 8039 y).trans mul)
    all_goals decide +kernel
  · apply doubled (a:=65537) (c:=4597096767821) (r:=23)
      (dp:=((h.repeats y).mp (by simp)).1) (rp:=by decide) h ((dvd_mul_left y 8039).trans mul)
    all_goals decide +kernel

end FermatFixed8039BinaryBlocks
#print axioms FermatFixed8039BinaryBlocks.indices
#print axioms FermatFixed8039BinaryBlocks.blocks
