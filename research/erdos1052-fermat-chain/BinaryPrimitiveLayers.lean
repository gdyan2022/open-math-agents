import BinarySeedResidues
import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4

/-! Each divisor d of the odd multiplier gives a distinct prime with
multiplicative order 2d for base 65536. The even-base argument uses
the cyclotomic order and valuation lemmas of the upstream R2.H1.R3.H1.R4 reduction. -/
namespace FermatPrimitiveBinaryLayers
open Finset Polynomial
open OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4
open scoped Classical

theorem even_base {z e:ℕ} (hz:3≤z) (even:2∣z) (he:1≤e) :
    ∃p:ℕ,p.Prime ∧ p≠2 ∧ p∣z^e+1 ∧ orderOf (z:ZMod p)=2*e := by
  let N := 2*e
  let V := (eval (z:ℤ) (cyclotomic N ℤ)).natAbs
  have hN : 1<N := by dsimp [N]; omega
  have hD : V∣z^e+1 := double_cyclo_dvd (by omega) (by omega)
  have nz (p : ℕ) (hp : p.Prime) (hd : p∣V) : ¬p∣z := by
    intro hpz
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow hpz (by omega : e≠0))).mpr (hd.trans hD))
  by_contra! bad
  have all (p : ℕ) (hp : p.Prime) (hd : p∣V) : p∣N := by
    by_contra hpN
    have hp2 : p≠2 := fun eq => hpN (eq ▸ dvd_mul_right 2 e)
    have o := cyclo_order hp hN.ne_zero hd
    rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ hp).mpr (Or.inr hpN)] at o
    exact bad p hp hp2 (hd.trans hD) o
  have large:=sub_one_lt_natAbs_cyclotomic_eval (n:=N) (q:=z) hN (by omega)
  change z-1<V at large
  have gt:1<V:=by omega
  obtain ⟨r,hr,hrd⟩:=Nat.exists_prime_and_dvd gt.ne'
  have hr2:r≠2:=fun eq=>nz r hr hrd (eq ▸ even)
  have rV : r∣V := hrd
  have rn := all r hr rV
  have uniq (p : ℕ) (hp : p.Prime) (hpV : p∣V) : p=r := by
    by_contra ne
    have a := other_index_prime hp hr (Ne.symm ne) hN.ne_zero (nz _ hp hpV) hpV rn
    have b := other_index_prime hr hp ne hN.ne_zero (nz _ hr rV) rV (all p hp hpV)
    omega
  have once := exceptional_once (by omega : 1<z) hN.le hr (hr.odd_of_ne_two hr2) rn rV
  have hb := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (q:=z) hN (by omega)
  change (z-1)^N.totient<V at hb
  have v0 : V≠0 := by omega
  have dv : V∣r := by
    rw [← Nat.factorization_le_iff_dvd v0 hr.ne_zero]
    intro p
    by_cases hp : p.Prime
    · by_cases h : p∣V
      · rw [uniq p hp h,hr.factorization_self]; exact once
      · rw [Nat.factorization_eq_zero_of_not_dvd h]; exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have t := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd rn)
  rw [Nat.totient_prime hr] at t
  have A : r ≤ 2^(r-1) := by have := (r-1).lt_two_pow_self; have := hr.pos; omega
  have B : 2^(r-1) ≤ (z-1)^N.totient :=
    (Nat.pow_le_pow_right (by decide : 0<2) t).trans (Nat.pow_le_pow_left (by omega) _)
  have := Nat.le_of_dvd hr.pos dv
  omega

theorem divisor_bound {z m:ℕ} (hz:3≤z) (even:2∣z) (odd:Odd m) :
    m.divisors.card≤(z^m+1).primeFactors.card := by
  classical
  let f:ℕ→ℕ:=fun d=>if hd:1≤d then (even_base hz even hd).choose else 0
  have facts (d:ℕ) (hd:d∈m.divisors) :
      (f d).Prime ∧ f d∣z^m+1 ∧ orderOf (z:ZMod (f d))=2*d := by
    have dp:=Nat.pos_of_mem_divisors hd
    have v:=(even_base hz even dp).choose_spec
    let p:=(even_base hz even dp).choose
    have eq:f d=p:=dif_pos dp
    rw [eq]
    obtain ⟨u,hu⟩:=Nat.dvd_of_mem_divisors hd
    have ou:Odd u:=Nat.not_even_iff_odd.mp (fun e=>odd.not_two_dvd_nat (hu ▸ e.two_dvd.mul_left d))
    have lift:=ou.nat_add_dvd_pow_add_pow (z^d) 1
    exact ⟨v.1,v.2.2.1.trans (by simpa only [hu,pow_mul,one_pow] using lift),v.2.2.2⟩
  apply card_le_card_of_injOn f
  · intro d hd
    have v:=facts d hd
    exact Nat.mem_primeFactors.mpr ⟨v.1,v.2.1,by positivity⟩
  · intro i hi j hj same
    have a:=(facts i hi).2.2
    have b:=(facts j hj).2.2
    rw [same] at a
    omega

open FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933

noncomputable def pick (d:ℕ) : ℕ :=
  if hd:1≤d then (even_base (z:=65536) (by decide) (by decide) hd).choose else 0

theorem layer {n y m d:ℕ} (h:Branch n y m) (dm:d∈m.divisors) :
    (pick d).Prime ∧ pick d≠2 ∧ pick d∣seed n ∧ orderOf (65536:ZMod (pick d))=2*d := by
  have pos:=Nat.pos_of_mem_divisors dm
  have spec:=(even_base (z:=65536) (by decide) (by decide) pos).choose_spec
  rw [show pick d=(even_base (z:=65536) (by decide) (by decide) pos).choose from dif_pos pos]
  refine ⟨spec.1,spec.2.1,spec.2.2.1.trans ?_,spec.2.2.2⟩
  have div:=FermatK4CutoffPrimes.layer h (Nat.dvd_of_mem_divisors dm)
  simpa only [seed,FermatOddSources.shift,add_comm (1:ℕ),pow_mul,show (2:ℕ)^16=65536 by decide] using div

theorem divisor_count {n y m:ℕ} (h:Branch n y m) :
    m.divisors.card≤(seed n).primeFactors.card := by
  simpa only [seed,h.exponent,pow_mul,show (2:ℕ)^16=65536 by decide] using divisor_bound (z:=65536) (by decide) (by decide) h.odd

theorem ordinary_count {n y m:ℕ} (h:Branch n y m) :
    m.divisors.card+8≤(ordinary n {65537,y}).card := by
  let B:=roots n y
  have nn:¬2∣seed n:=by
    have ap:=h.exponent
    have mp:=h.odd.pos
    have e:=dvd_pow_self 2 (by omega : n.factorization 2≠0)
    unfold seed
    omega
  have cover:(seed n).primeFactors⊆insert 65537 (insert y B):=by
    intro p hp
    have pp:=Nat.prime_of_mem_primeFactors hp
    have dvd:=Nat.dvd_of_mem_primeFactors hp
    by_cases v:p=65537
    · simp [v]
    by_cases w:p=y
    · simp [w]
    have nt:p≠2:=fun e=>nn (e ▸ dvd)
    have mem:=EarlierPairArithmetic.FermatOddSources.member h.perfect (binary h) pp nt
      (by simpa only [seed,EarlierPairArithmetic.FermatOddSources.shift,add_comm] using dvd)
    have po:p∈ordinary n {65537,y}:=mem_filter.mpr ⟨mem,by simp [v,w]⟩
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨mem_sdiff.mpr ⟨po,fun c=>base_free h c dvd⟩,dvd⟩))
  have cap:=(divisor_count h).trans (card_le_card cover)
  have zi:=card_insert_le 65537 (insert y B)
  have yi:=card_insert_le y B
  have bound:B.card≤(outside n y).card:=card_le_card (filter_subset _ _)
  have split:=card_sdiff_add_card_eq_card (base h)
  change (outside n y).card+core.card=(ordinary n {65537,y}).card at split
  have cs:core.card=10:=by decide +kernel
  omega

end FermatPrimitiveBinaryLayers

namespace FermatBinaryLayerSpacing
open FermatPrimitiveBinaryLayers FermatK4MultiplierWindow FermatBinaryPartition
open Finset EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933

theorem modulus {n y m d:ℕ} (h:Branch n y m) (dm:d∈m.divisors) (nontrivial:1<d) :
    192*d∣pick d-1 := by
  let p:=pick d
  obtain ⟨pp,nt,pd,ord⟩:=layer h dm
  change p.Prime at pp
  let _ : Fact p.Prime:=⟨pp⟩
  change p≠2 at nt
  change p∣seed n at pd
  change orderOf (65536:ZMod p)=2*d at ord
  have nz:(65536:ZMod p)≠0:=by
    intro eq
    have dv:p∣65536:=(ZMod.natCast_eq_zero_iff _ _).mp eq
    exact nt ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow (show p∣2^16 from dv)))
  have classOrder:=ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at classOrder
  have ddiv:d∣p-1:=(dvd_mul_left d 2).trans classOrder
  have fresh:p≠65537:=by
    intro eq
    have congr:(65536:ℕ)^2 ≡ 1 [MOD p] := by rw [eq]; decide +kernel
    have two:(65536:ZMod p)^2=1:=by
      exact_mod_cast ((ZMod.natCast_eq_natCast_iff (65536^2) 1 p).mpr congr)
    have v:=orderOf_dvd_of_pow_eq_one two
    rw [ord] at v
    have :=Nat.le_of_dvd (by decide : 0<2) v
    omega
  have res:=FermatBinaryCongruences.other_residue h pp fresh pd
    (fun minor ne=>FermatMinorityPartnerFree.off h ne minor)
  have ple:=pp.two_le
  have mod:192∣p-1:=by omega
  have dis:Nat.Coprime 192 d:=by
    apply Nat.coprime_of_dvd
    intro q qp q192 qd
    have lo:=FermatK4First193.least_prime h qp (qd.trans (Nat.dvd_of_mem_divisors dm))
    have hi:=Nat.le_of_dvd (by decide : 0<192) q192
    omega
  exact dis.mul_dvd_of_dvd_of_dvd mod ddiv

theorem large_ordinary {n y m d:ℕ} (h:Branch n y m) (dm:d∈m.divisors) (nontrivial:1<d)
    (limit:17000000≤192*d+1) :
    ∃p∈ordinary n {65537,y},p∣seed n ∧ orderOf (65536:ZMod p)=2*d ∧ 192*d+1≤p := by
  obtain ⟨pp,nt,pd,ord⟩:=layer h dm
  have two:=pp.two_le
  have bound:=Nat.le_of_dvd (by omega : 0<pick d-1) (modulus h dm nontrivial)
  have yh:=h.upper
  have ne:pick d≠65537:=by omega
  have ny:pick d≠y:=by omega
  have mem:=EarlierPairArithmetic.FermatOddSources.member h.perfect (FermatK4CutoffPrimes.binary h) pp nt
    (by simpa only [seed,EarlierPairArithmetic.FermatOddSources.shift,add_comm] using pd)
  exact ⟨pick d,mem_filter.mpr ⟨mem,by simp [ne,ny]⟩,pd,ord,by omega⟩

end FermatBinaryLayerSpacing

/-! Binary roots occupy little of the 2-adic valuation balance. -/
namespace FermatRemainderMass
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933

theorem root_card {n y m:ℕ} (h:Branch n y m) (ne:y≠65537) :
    15*(roots n y).card≤n.factorization 2 := by
  let a:=n.factorization 2
  let B:=roots n y
  have yl:=h.lower
  have pair:∀p∈({65537,y}:Finset ℕ),25000≤p:=by
    intro p mem
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with v|v <;> omega
  obtain ⟨_,small,_⟩:=FermatTwoEven7933.ordinary_data h.perfect h.repeats pair h.known h.gap
  have floor (p:ℕ) (pm:p∈B) : (2:ℕ)^15≤p:=by
    have po: p∈outside n y:=(mem_filter.mp pm).1
    have large:49468≤p:=by
      by_contra! v
      exact (mem_sdiff.mp po).2 (small p (mem_sdiff.mp po).1 v)
    omega
  have prod:(2:ℕ)^(15*B.card)≤∏p∈B,p:=by
    rw [pow_mul]
    simpa only [Finset.prod_const] using
      prod_le_prod (fun (_:ℕ) (_: _)=>Nat.zero_le (2^15)) floor
  have factor:=FermatBinaryRootLoss.decomposition h ne
  have pos:0<65537*y^(seed n).factorization y:=Nat.mul_pos (by decide) (pow_pos (by omega) _)
  have sd:(∏p∈B,p) ≤ seed n:=by rw [factor]; exact Nat.le_mul_of_pos_left _ pos
  have ap:0<a:=by have :=h.exponent; have :=h.odd.pos; dsimp [a]; omega
  have xp:1<(2:ℕ)^a:=one_lt_pow₀ (by decide) ap.ne'
  have next:seed n<2^(a+1):=by change 2^a+1<_; rw [pow_succ]; omega
  have res:15*B.card<a+1:=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ((prod.trans sd).trans_lt next)
  change 15*B.card≤a
  omega

theorem mass {n y m:ℕ} (h:Branch n y m) (ne:y≠65537) (ey:Even (n.factorization y))
    (ez:Even (n.factorization 65537)) :
    14*n.factorization 2≤555+15*(∑p∈remainder n y,(p+1).factorization 2) := by
  have c:=root_card h ne
  have v:=FermatBinaryPartition.mass h ne ey ez
  omega

end FermatRemainderMass
