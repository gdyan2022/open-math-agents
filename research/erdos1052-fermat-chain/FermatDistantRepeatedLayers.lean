import FermatDistantRepeatedRoots
import FermatFixed8039LayerSuccessor

/-! Each odd divisor of a repeated exponent supplies a different distant
ordinary prime in the corresponding cyclotomic block. -/
namespace FermatDistantRepeatedLayers
open Finset Polynomial FermatK4MultiplierWindow FermatBinaryPartition FermatWindowRankByPrefix
open FermatFixed8039Phase (y)
open FermatSquarefreeRow7933 (half)
open FermatFixed8039Rows (Good)
open FermatFixed8039DivisorCount (oddPart)
open FermatFixed8039LayerSuccessor (block)
open FermatSymbolicCyclotomicPair (value)
open FermatAdaptiveSeparation FermatActualExterior FermatOddSources

private theorem large {b d D:ℕ} (dh:0<d) (top:2^(D+2)≤b):2^D<block b d:=by
  have exp:2^(D+2)=4*(2^D):=by ring
  have pp:0<(2:ℕ)^D:=Nat.two_pow_pos _
  by_cases first:d=1
  · rw [block,if_pos first]
    omega
  rw [block,if_neg first]
  have lb:=sub_one_lt_natAbs_cyclotomic_eval (n:=2*d) (q:=b) (by omega) (by omega)
  change b-1<value b (2*d) at lb
  omega

theorem selected {n m x M W D L J:ℕ} {S:Finset ℕ} (h:Branch n y m) (rep:x∈({65537,y}:Finset ℕ)) (g:Good n x M)
    (base:2^L≤x) (mult:2^J∣n.factorization x) (sub:S⊆(oddPart (n.factorization x)).divisors)
    (wide:∀d∈S,∀b:ℕ,2^(L*2^J)≤b → 2^D<block b d)
    (frac:∃N den:ℕ,0<den ∧ den≤2^D ∧ (∏p∈smallPrimes n y W,unit p)=ratio N den):
    S.card≤((half n x).primeFactors.filter (fun p=>W<p)).card:=by
  classical
  let e:=n.factorization x
  let k:=e.factorization 2
  let v:=2^k
  let b:=x^v
  let I:=(oddPart e).divisors
  let C:=block b
  obtain ⟨xp,nt,sq⟩:=(h.repeats x).mp rep
  have ep:2≤e:=(xp.pow_dvd_iff_le_factorization h.perfect.2.ne').mp sq
  have xn:=Nat.mem_primeFactors.mpr ⟨xp,(dvd_pow_self x (by decide : 2≠0)).trans sq,h.perfect.2.ne'⟩
  have high:J≤k:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : e≠0)).mp mult
  have vv:2^J≤v:=Nat.pow_le_pow_right (by decide) high
  have top:2^(L*2^J)≤b:=by
    calc 2^(L*2^J)=(2^L)^(2^J):=pow_mul _ _ _
         _≤x^(2^J):=Nat.pow_le_pow_left base _
         _≤b:=Nat.pow_le_pow_right xp.pos vv
  have ot:Odd (oddPart e):=Nat.not_even_iff_odd.mp (fun ev=>Nat.not_dvd_ordCompl Nat.prime_two (by omega : e≠0) ev.two_dvd)
  have decomposition:v*oddPart e=e:=Nat.ordProj_mul_ordCompl_eq_self e 2
  have balance:(∏d∈I,C d)=half n x:=by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    have de:=FermatFixed8039LayerSuccessor.product (Nat.one_lt_pow (Nat.two_pow_pos _).ne' xp.one_lt) (show Odd (x^v) from (xp.odd_of_ne_two nt).pow) ot
    change 2*(∏d∈I,C d)=(x^v)^(oddPart e)+1 at de
    rw [←pow_mul,decomposition] at de
    have full:=g.2.2.1
    rw [Nat.prod_primeFactors_of_squarefree g.2.1] at full
    exact de.trans (by simpa only [e,shift,Nat.add_comm (1:ℕ)] using full)
  have source:shift n x=2*half n x:=by
    have full:=g.2.2.1
    rwa [Nat.prod_primeFactors_of_squarefree g.2.1] at full
  let P:=(half n x).primeFactors.filter (fun p=>W<p)
  have find (d:ℕ) (sm:d∈S):∃p∈P,p∣C d:=by
    have dm:d∈I:=sub sm
    have dv:C d∣half n x:=balance ▸ dvd_prod_of_mem C dm
    have subset: (C d).primeFactors⊆(half n x).primeFactors:=Nat.primeFactors_mono dv g.2.1.ne_zero
    have gt:2^D<C d:=wide d sm b top
    by_contra! miss
    have inc:(C d).primeFactors⊆smallPrimes n y W:=by
      intro p pm
      have largeMem:=subset pm
      have po:=(mem_sdiff.mp (g.2.2.2.1 p largeMem).1).1
      apply mem_filter.mpr
      refine ⟨po,?_⟩
      by_contra! above
      exact miss p (mem_filter.mpr ⟨largeMem,above⟩) (Nat.dvd_of_mem_primeFactors pm)
    obtain ⟨N,den,positive,cut,eq⟩:=frac
    have off:x∉smallPrimes n y W:=fun hp=>(mem_filter.mp (mem_filter.mp hp).1).2 rep
    have div:=FermatPrefixSourceDivisors.source_product h (filter_subset (·≤W) (ordinary n {65537,y})) xn off inc
      (fun p pm=>by change p∣FermatOddSources.shift n x; rw [source]; exact dvd_mul_of_dvd_right ((Nat.dvd_of_mem_primeFactors pm).trans dv) 2) positive eq
    rw [Nat.prod_primeFactors_of_squarefree (g.2.1.squarefree_of_dvd dv)] at div
    exact gt.not_ge ((Nat.le_of_dvd positive div).trans cut)
  let pick (d:ℕ):ℕ:=if dm:d∈S then (find d dm).choose else 0
  have spec {d:ℕ} (dm:d∈S):pick d∈P ∧ pick d∣C d:=by
    simp only [pick,dif_pos dm]
    exact (find d dm).choose_spec
  apply card_le_card_of_injOn pick (fun _ sm=>(spec sm).1)
  intro a am b bm eq
  by_contra ne
  have pair:({a,b}:Finset ℕ)⊆I:=insert_subset (sub am) (singleton_subset_iff.mpr (sub bm))
  have dv:=prod_dvd_prod_of_subset _ _ C pair
  rw [prod_pair ne,balance] at dv
  have both:=Nat.mul_dvd_mul (spec am).2 (eq ▸ (spec bm).2)
  exact (Nat.squarefree_iff_prime_squarefree.mp g.2.1) (pick a)
    (Nat.prime_of_mem_primeFactors (mem_filter.mp (spec am).1).1) (both.trans dv)

theorem row {n m x M W D L J:ℕ} (h:Branch n y m) (rep:x∈({65537,y}:Finset ℕ)) (g:Good n x M)
    (base:2^L≤x) (mult:2^J∣n.factorization x) (room:D+2≤L*2^J)
    (frac:∃N den:ℕ,0<den ∧ den≤2^D ∧ (∏p∈smallPrimes n y W,unit p)=ratio N den):
    (oddPart (n.factorization x)).divisors.card≤((half n x).primeFactors.filter (fun p=>W<p)).card:=by
  apply selected h rep g base mult (Subset.rfl) _ frac
  intro d dm b top
  exact large (Nat.pos_of_mem_divisors dm) ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) room).trans top)

set_option maxRecDepth 12000 in
theorem fixed {n m:ℕ} (h:Branch n y m):
    (oddPart (n.factorization 65537)).divisors.card≤((half n 65537).primeFactors.filter (fun p=>10^40<p)).card:=by
  have cap:FermatSmoothParityCount.count 133 9 7≤909:=by rw [FermatSmoothCountArithmetic.count_eq]; decide +kernel
  have frac:=FermatPrefixSourceDivisors.fraction (W:=10^40) h (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cap
  exact row (L:=16) (J:=13) h (by simp) (FermatFixed8039Rows.fixed_refined h) (by decide)
    (FermatFixed8039FixedPhase.phases h).1 (by decide) frac

set_option maxRecDepth 12000 in
theorem partner {n m:ℕ} (h:Branch n y m):
    (oddPart (n.factorization y)).divisors.card≤((half n y).primeFactors.filter (fun p=>10^75<p)).card:=by
  have cap:FermatSmoothParityCount.count 250 16 13≤5003:=by rw [FermatSmoothCountArithmetic.count_eq]; decide +kernel
  have frac:=FermatPrefixSourceDivisors.fraction (W:=10^75) h (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) cap
  exact row (L:=20) (J:=16) h (by simp) (FermatFixed8039Rows.rows h).1 (by decide)
    (FermatFixed8039Higher.partner_phase h) (by decide) frac

end FermatDistantRepeatedLayers
#print axioms FermatDistantRepeatedLayers.selected
#print axioms FermatDistantRepeatedLayers.row
#print axioms FermatDistantRepeatedLayers.fixed
#print axioms FermatDistantRepeatedLayers.partner
