import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1
import Mathlib

/-! Repeated odd primes in the 7933 and 19423 family of Erdős 1052.

Assume the known ten prime divisors and gap below 49468 from the merged
7933 branch, as in #39881. For binary exponent at least 48, the sum of
reciprocals of the repeated odd primes exceeds 1/1000000. Under the
sparse-product hypothesis there are at most 1904 such primes, one below
1904000000. These statements apply to all sizes of the repeated support.

@meteorite6's earlier all-rank proof in PR #93213 at 39fd291c93ff2cc46f448beb3ba9407329ac3450
gives a reciprocal sum greater than 131/136000000 and cardinality at most
1977 with the same binary exponent threshold. The estimates below include
one more potential supplier at 17325313. The geometric bounds build on the
ordinary-path argument of @adammcarter and the Mersenne estimate of @drdedge.

The last section shows that the smallest repeated odd prime, if in the
interval [25000,10000000] and of odd exponent, belongs to a list of nine.
Below one million the list has four entries, all seven modulo twelve. -/

namespace FermatOddSources
open Finset
def shift (n u : ℕ) := 1+u^n.factorization u

theorem total {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏u∈n.primeFactors,shift n u)=2*n :=
  (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.2.ne').symm.trans
    (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).2

theorem member {n u t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (mu:u∈n.primeFactors)
    (tp:t.Prime) (nt:t≠2) (dt:t∣shift n u) : t∈n.primeFactors.erase 2 := by
  have h := dt.trans (dvd_prod_of_mem (shift n) mu)
  rw [total hn] at h
  exact mem_erase.mpr ⟨nt,Nat.mem_primeFactors.mpr ⟨tp,(tp.dvd_mul.mp h).resolve_left
    (fun d => nt ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp d)),hn.2.ne'⟩⟩

theorem unique {n t u v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (tp:t.Prime) (nt:t≠2)
    (one:n.factorization t=1) (mu:u∈n.primeFactors) (mv:v∈n.primeFactors)
    (du:t∣shift n u) (dv:t∣shift n v) : u=v := by
  by_contra ne
  have sub : ({u,v}:Finset ℕ)⊆n.primeFactors := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl <;> assumption
  have h := prod_dvd_prod_of_subset _ _ (shift n) sub
  rw [prod_pair ne,total hn] at h
  have dt : t^2∣2*n := by rw [pow_two]; exact (mul_dvd_mul du dv).trans h
  have dn := (((Nat.coprime_primes tp Nat.prime_two).mpr nt).pow_left 2).dvd_of_dvd_mul_left dt
  have large := (tp.pow_dvd_iff_le_factorization hn.2.ne').mp dn
  omega

end FermatOddSources

namespace FermatMersenneTail
open Finset
private theorem sum_fourfold (f : ℕ → ℚ) : ∀ (n : ℕ) (T : Finset ℕ) (x : ℚ),
    T.card=n → 0<x → (∀q∈T,x≤f q) →
    (∀q∈T,∀r∈T,q<r → 4*f q≤f r) →
    (∑q∈T, 2/f q) ≤ 8/(3*x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro T x card hx _ _
    rw [Finset.card_eq_zero.mp card, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro T x card hx lo step
    have ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q,hq,small⟩ : ∃q∈T,∀r∈T,q≤r :=
      ⟨T.min' ne, Finset.min'_mem T ne, fun r hr => Finset.min'_le T r hr⟩
    have fq : 0<f q := hx.trans_le (lo q hq)
    have rest := ih (T.erase q) (4*f q)
      (by rw [Finset.card_erase_of_mem hq, card]; rfl) (by positivity)
      (fun r hr => step q hq r (Finset.mem_of_mem_erase hr)
        (lt_of_le_of_ne (small r (Finset.mem_of_mem_erase hr))
          (Finset.ne_of_mem_erase hr).symm))
      (fun y hy z hz => step y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz))
    rw [← Finset.add_sum_erase T _ hq]
    calc
      2/f q + (∑r∈T.erase q,2/f r) ≤ 2/f q+8/(3*(4*f q)) := add_le_add_right rest _
      _ = 8/(3*f q) := by field_simp [ne_of_gt fq]; ring
      _ ≤ 8/(3*x) := by
        rw [div_le_div_iff₀ (by positivity : 0<3*f q) (by positivity : 0<3*x)]
        linarith [lo q hq]

theorem mersenne_excess_sum {M : Finset ℕ} {e : ℕ} (he : 2≤e)
    (hm : ∀ p∈M, ∃ k:ℕ, e≤k ∧ k%2=1 ∧ p+1=2^k) :
    (∑p∈M, 2/((p:ℚ)-1)) ≤ 8/(3*((2:ℚ)^e-2)) := by
  have cap : 4≤(2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0<2) he
  have cap' : (4:ℚ)≤(2:ℚ)^e := by exact_mod_cast cap
  refine sum_fourfold (fun p:ℕ => (p:ℚ)-1) M.card M ((2:ℚ)^e-2) rfl (by linarith) ?_ ?_
  · intro p hp
    obtain ⟨k,hk,_,eq⟩ := hm p hp
    have h : (2:ℕ)^e≤p+1 := by rw [eq]; exact Nat.pow_le_pow_right (by decide : 0<2) hk
    have h' : (2:ℚ)^e≤(p:ℚ)+1 := by exact_mod_cast h
    linarith
  · intro p hp r hr pr
    obtain ⟨k,_,hk,eq⟩ := hm p hp
    obtain ⟨j,_,hj,er⟩ := hm r hr
    have lt : k<j := by
      by_contra! kj
      have zz := Nat.pow_le_pow_right (by decide : 0<2) kj
      omega
    have kj : k+2≤j := by omega
    have jump : (4:ℕ)*(p+1)≤r+1 := calc
      4*(p+1) = (2:ℕ)^(k+2) := by rw [eq,pow_add]; ring
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide : 0<2) kj
      _ = r+1 := er.symm
    have z : (4:ℚ)*((p:ℚ)+1)≤(r:ℚ)+1 := by exact_mod_cast jump
    linarith

end FermatMersenneTail

/- Finite reciprocal estimates for exceptional leaves in the ordinary-prime
forest. The argument assigns each nontrivial divisor to its least prime and
the quotient, so it has no infinite-series convergence assumptions. -/
namespace FermatSmoothLeaves
open Finset

def invN (r : ℕ) : ℚ := 1/(r:ℚ)

private theorem positive (r : ℕ) : 0 ≤ invN r := by unfold invN; positivity

/-- An upper bound valid for every finite set of nontrivial positive
integers with their prime divisors in S. -/
theorem reciprocals {S U : Finset ℕ} (good : ∀u∈U, 1<u ∧
    ∀p : ℕ, p.Prime → p∣u → p∈S) (hs : (∑p∈S, invN p)<1) :
    (∑u∈U,invN u) ≤ (∑p∈S,invN p)/(1-∑p∈S,invN p) := by
  classical
  let M := ∏u∈U,u
  have nz : M≠0 := Finset.prod_ne_zero_iff.mpr (fun u hu => (lt_trans Nat.zero_lt_one (good u hu).1).ne')
  let D := M.divisors
  have memD {d : ℕ} : d∈D ↔ d∣M := by simp [D,Nat.mem_divisors,nz]
  have unit : 1∈D := memD.mpr (one_dvd M)
  have inc : U⊆D.erase 1 := by
    intro u hu
    exact mem_erase.mpr ⟨(good u hu).1.ne',memD.mpr (dvd_prod_of_mem (fun v : ℕ=>v) hu)⟩
  let index := fun u : ℕ => (u.minFac,u/u.minFac)
  have recover (u : ℕ) : (index u).1*(index u).2=u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
  have inj : Function.Injective index := fun a b eq => by simpa only [recover] using congrArg (fun x : ℕ×ℕ=>x.1*x.2) eq
  have imageSub : (D.erase 1).image index ⊆ S ×ˢ D := by
    intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨ne,mu⟩ := mem_erase.mp hu
    have pu := Nat.minFac_prime ne
    have dv := Nat.minFac_dvd u
    have dM := dv.trans (memD.mp mu)
    obtain ⟨v,hv,dv'⟩ := (Prime.dvd_finsetProd_iff pu.prime (fun v : ℕ => v)).mp dM
    exact mem_product.mpr ⟨(good v hv).2 _ pu dv',memD.mpr
      ((Nat.div_dvd_of_dvd dv).trans (memD.mp mu))⟩
  let f := fun x : ℕ×ℕ => invN x.1*invN x.2
  have splits (u : ℕ) : invN u=f (index u) := by
    calc invN u=invN ((index u).1*(index u).2) := congrArg invN (recover u).symm
         _=f (index u) := by simp [f,invN,one_div,mul_comm]
  have step : (∑u∈D.erase 1,invN u) ≤ (∑p∈S,invN p)*(∑u∈D,invN u) := by
    calc (∑u∈D.erase 1,invN u)=(∑x∈(D.erase 1).image index,f x) := by
           rw [sum_image inj.injOn]
           exact sum_congr rfl (fun i _=>splits i)
         _≤∑x∈S ×ˢ D,f x := sum_le_sum_of_subset_of_nonneg imageSub
           (fun x _ _=>mul_nonneg (positive _) (positive _))
         _=(∑p∈S,invN p)*(∑u∈D,invN u) := by
           rw [sum_product]
           simp only [f,←mul_sum,←sum_mul]
  have total := sum_erase_add D invN unit
  have one : invN 1=1 := by norm_num [invN]
  rw [one] at total
  have upper : (∑u∈U,invN u) ≤ ∑u∈D.erase 1,invN u :=
    sum_le_sum_of_subset_of_nonneg inc (fun u _ _=>positive u)
  apply upper.trans
  apply (le_div_iff₀ (by linarith)).2
  rw [←total] at step
  nlinarith

end FermatSmoothLeaves

/- Upper bound on ordinary leaf weights when the odd part of each shift
is supported on the exceptional primes. For fixed odd part the binary
exponent has prescribed parity, giving a geometric bound with ratio 1/4. -/
namespace FermatLeafWeights
open Finset FermatSmoothLeaves

private theorem quarter_sum (K : Finset ℕ) :
    (∑j∈K,(1/4:ℚ)^j) ≤ 4/3 := by
  let N := K.sup id+1
  have inc : K⊆range N := by
    intro i hi
    have le : i≤K.sup id := Finset.le_sup (f:=id) hi
    exact mem_range.mpr (by dsimp [N]; omega)
  calc _ ≤ ∑j∈range N,(1/4:ℚ)^j := sum_le_sum_of_subset_of_nonneg inc (fun _ _ _=>by positivity)
       _ ≤ (1/4:ℚ)^0/(1-1/4) := by simpa using
              (geom_sum_Ico_le_of_lt_one (by norm_num : 0≤(1/4:ℚ)) (by norm_num : (1/4:ℚ)<1)
                (m:=0) (n:=N))
       _ = _ := by norm_num

/-- Distinct leaves are encoded by their odd part and their index in the
appropriate parity class of dyadic exponents. -/
theorem debit {S L : Finset ℕ} {core idx : ℕ→ℕ}
    (good : ∀q∈L, 1<core q ∧ ∀p : ℕ, p.Prime → p∣core q → p∈S)
    (inj : Set.InjOn (fun q => (core q,idx q)) L)
    (bound : ∀q∈L, (2:ℚ)/((q:ℚ)+1) ≤ invN (core q)*(1/4:ℚ)^idx q)
    (small : (∑p∈S,invN p)<1) :
    (∑q∈L,(2:ℚ)/((q:ℚ)+1)) ≤ 4/3*((∑p∈S,invN p)/(1-∑p∈S,invN p)) := by
  let U := L.image core
  let J := L.image idx
  let code := fun q => (core q,idx q)
  let f := fun x : ℕ×ℕ => invN x.1*(1/4:ℚ)^x.2
  have inc : L.image code ⊆ U ×ˢ J := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_image_of_mem core hq,mem_image_of_mem idx hq⟩
  have hu : ∀u∈U, 1<u ∧ ∀p : ℕ, p.Prime → p∣u → p∈S := by
    intro u mu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp mu
    exact good q hq
  have sum := reciprocals hu small
  calc (∑q∈L,(2:ℚ)/((q:ℚ)+1)) ≤ ∑q∈L,f (code q) := sum_le_sum bound
       _ = ∑y∈L.image code,f y := (sum_image (f:=f) inj).symm
       _ ≤ ∑y∈U ×ˢ J,f y := sum_le_sum_of_subset_of_nonneg inc (fun y _ _=>by dsimp [f,invN]; positivity)
       _ = (∑u∈U,invN u)*(∑j∈J,(1/4:ℚ)^j) := by
         rw [sum_product]
         simp only [f,←mul_sum,←sum_mul]
       _ ≤ ((∑p∈S,invN p)/(1-∑p∈S,invN p))*(4/3) := by
         apply mul_le_mul sum (quarter_sum J) (sum_nonneg (fun _ _=>by positivity))
         exact le_trans (sum_nonneg (fun q _=>by dsimp [invN]; positivity)) sum
       _ = _ := mul_comm _ _

private theorem prod_lower {L : Finset ℕ} (b : ℕ→ℚ) (unit : ∀q∈L, 0≤b q ∧ b q≤1) :
    1-(∑q∈L,b q) ≤ ∏q∈L,(1-b q) := by
  induction L using Finset.induction_on with
  | empty => simp
  | insert q R no ih =>
    have hq := unit q (mem_insert_self _ _)
    have hr := fun r (mr : r∈R) => unit r (mem_insert_of_mem mr)
    have s0 : 0≤∑r∈R,b r := sum_nonneg (fun r mr=>(hr r mr).1)
    have h := mul_le_mul_of_nonneg_left (ih hr) (sub_nonneg.mpr hq.2)
    rw [sum_insert no,prod_insert no]
    nlinarith only [h,mul_nonneg hq.1 s0]

theorem product_le {L : Finset ℕ} {D : ℚ} (valid : ∀q∈L,1<q)
    (debits : (∑q∈L,(2:ℚ)/((q:ℚ)+1))≤D) (low : D<1) :
    (∏q∈L,(((q:ℚ)+1)/((q:ℚ)-1))) ≤ 1/(1-D) := by
  let b := fun q : ℕ => (2:ℚ)/((q:ℚ)+1)
  have lt (q : ℕ) (mq : q∈L) : b q<1 := by
    have qs : (1:ℚ)<q := by exact_mod_cast valid q mq
    dsimp [b]
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have each (q : ℕ) (mq : q∈L) : ((q:ℚ)+1)/((q:ℚ)-1)=(1-b q)⁻¹ := by
    have qs : (1:ℚ)<q := by exact_mod_cast valid q mq
    dsimp [b]
    have eq : 1-(2:ℚ)/((q:ℚ)+1)=((q:ℚ)-1)/((q:ℚ)+1) := by
      field_simp
      ring
    rw [eq,inv_div]
  have eq := Finset.prod_congr (s₁:=L) rfl each
  rw [eq,Finset.prod_inv_distrib,one_div]
  apply inv_anti₀ (by linarith)
  exact (sub_le_sub_left debits 1).trans (prod_lower b
    (fun q mq=>⟨by dsimp [b]; positivity,(lt q mq).le⟩))

end FermatLeafWeights

/- Apply the finite reciprocal estimate to the genuine shifts of
residue-one ordinary primes. The odd part determines the parity of the
binary exponent, so two shifts with the same odd part and parity index
are equal. -/
namespace FermatSmoothBinary
open Finset FermatSmoothLeaves FermatLeafWeights

private theorem codes {L : Finset ℕ} {j u : ℕ→ℕ}
    (lo : ∀q∈L, 0<j q) (eq : ∀q∈L, q+1=2^j q*u q)
    (res : ∀q∈L, q%3=1) :
    Set.InjOn (fun q=>(u q,(j q-1)/2)) L := by
  intro x mx y my same
  have uxy : u x=u y := congrArg Prod.fst same
  have idx : (j x-1)/2=(j y-1)/2 := congrArg Prod.snd same
  have x1 := lo x mx
  have y1 := lo y my
  have ex := eq x mx
  have ey := eq y my
  have rx := res x mx
  have ry := res y my
  have samej : j x=j y := by
    by_contra ne
    have adj : j x=j y+1 ∨ j y=j x+1 := by omega
    rcases adj with a|a
    · have step : x+1=2*(y+1) := by rw [ex,ey,a,uxy,pow_succ]; ring
      omega
    · have step : y+1=2*(x+1) := by rw [ey,ex,a,uxy,pow_succ]; ring
      omega
  rw [samej,uxy,←ey] at ex
  omega

private theorem cost {q u j : ℕ} (ju : 0<j) (uu : 0<u) (eq : q+1=2^j*u) :
    (2:ℚ)/((q:ℚ)+1) ≤ invN u*(1/4:ℚ)^((j-1)/2) := by
  let k := (j-1)/2
  have e : 2*k+1≤j := by dsimp [k]; omega
  have p := Nat.pow_le_pow_right (by decide : 0<2) e
  have bn : 2*4^k*u≤q+1 := by
    rw [eq]
    apply Nat.mul_le_mul_right
    calc 2*4^k = 4^k*2 := Nat.mul_comm _ _
         _ = 2^(2*k+1) := by rw [pow_succ,pow_mul]; rfl
         _ ≤ 2^j := p
  have br : (2:ℚ)*4^k*(u:ℚ)≤(q:ℚ)+1 := by exact_mod_cast bn
  have pu : (0:ℚ)<u := by exact_mod_cast uu
  have power : (0:ℚ)<4^k := by positivity
  change (2:ℚ)/((q:ℚ)+1) ≤ (1/(u:ℚ))*(1/(4:ℚ))^k
  rw [div_pow,one_pow,one_div_mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (mul_pos pu power)).2
  nlinarith only [br]

theorem bound {S L : Finset ℕ} {j u : ℕ→ℕ}
    (lo : ∀q∈L, 0<j q) (eq : ∀q∈L, q+1=2^j q*u q)
    (res : ∀q∈L, q%3=1)
    (smooth : ∀q∈L, 1<u q ∧ ∀p : ℕ, p.Prime → p∣u q → p∈S)
    (small : (∑p∈S,invN p)<1) :
    (∑q∈L,(2:ℚ)/((q:ℚ)+1)) ≤ 4/3*((∑p∈S,invN p)/(1-∑p∈S,invN p)) :=
  debit smooth (codes lo eq res)
    (fun q mq=>cost (lo q mq) (lt_trans Nat.zero_lt_one (smooth q mq).1) (eq q mq)) small

end FermatSmoothBinary

/- Convert the original sparse product into an explicit bound for the
sum of prime reciprocals and hence for the non-Mersenne leaf product. -/
namespace FermatSparseCost
open Finset FermatSmoothLeaves FermatLeafWeights

private theorem lower {S : Finset ℕ} (f : ℕ→ℚ) (nonneg : ∀p∈S, 0≤f p) :
    1+(∑p∈S,f p) ≤ ∏p∈S,(1+f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert q R no ih =>
    have q0 := nonneg q (mem_insert_self _ _)
    have rest := fun r (mr : r∈R) => nonneg r (mem_insert_of_mem mr)
    have s0 := Finset.sum_nonneg rest
    have z := mul_le_mul_of_nonneg_left (ih rest) (show 0≤1+f q by linarith)
    rw [sum_insert no,prod_insert no]
    nlinarith only [z,mul_nonneg q0 s0]

theorem harmonic {S : Finset ℕ} (size : ∀p∈S, S.card+3≤p)
    (prod : (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))))≤2101/2097) :
    (∑p∈S,invN p) ≤ 4/(2097*((S.card:ℚ)+3)) := by
  let c : ℚ := S.card+3
  have cpos : 0<c := by dsimp [c]; positivity
  have term (p : ℕ) (hp : p∈S) : 1+c*invN p ≤ ((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ)) := by
    have h : (S.card:ℚ)+3≤p := by exact_mod_cast size p hp
    have den : 0<(p:ℚ)-2-(S.card:ℚ) := by linarith
    have pp : 0<(p:ℚ) := by linarith
    have inv : invN p≤1/((p:ℚ)-2-(S.card:ℚ)) := by
      dsimp [invN]
      apply one_div_le_one_div_of_le den
      have hh := Nat.cast_nonneg (α:=ℚ) S.card
      linarith
    calc 1+c*invN p ≤ 1+c*(1/((p:ℚ)-2-(S.card:ℚ))) :=
           add_le_add_right (mul_le_mul_of_nonneg_left inv cpos.le) _
         _ = _ := by dsimp [c]; field_simp; ring
  have cost := (lower (S:=S) (fun p=>c*invN p) (fun p _=>by dsimp [invN]; positivity)).trans
    ((Finset.prod_le_prod (fun p _=>by dsimp [invN]; positivity) term).trans prod)
  rw [←Finset.mul_sum] at cost
  apply (le_div_iff₀ (by positivity)).2
  dsimp [c] at cost
  nlinarith only [cost]

theorem nonmersenne {S L : Finset ℕ} (base : ∀q∈L, 1<q ∧ q%3=1)
    (leaf : ∀q∈L, 2∣q+1 ∧ (q+1)/2^(q+1).factorization 2≠1 ∧
      ∀p : ℕ, p.Prime → p≠2 → p∣q+1 → p∈S)
    (small : (∑p∈S,invN p)<1)
    (lt : 4/3*((∑p∈S,invN p)/(1-∑p∈S,invN p))<1) :
    (∏q∈L,(((q:ℚ)+1)/((q:ℚ)-1))) ≤
    1/(1-4/3*((∑p∈S,invN p)/(1-∑p∈S,invN p))) := by
  let j := fun q : ℕ=>(q+1).factorization 2
  let u := fun q : ℕ=>(q+1)/2^(j q)
  have e (q : ℕ) : q+1=2^(j q)*u q := (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
  have lo := fun q (mq : q∈L)=>Nat.prime_two.factorization_pos_of_dvd
    (show q+1≠0 by omega) (leaf q mq).1
  have smooth (q : ℕ) (mq : q∈L) : 1<u q ∧ ∀p : ℕ, p.Prime → p∣u q → p∈S := by
    have nz : q+1≠0 := by omega
    have pos : 0<u q := Nat.ordCompl_pos 2 nz
    have n1 : u q≠1 := (leaf q mq).2.1
    refine ⟨by omega,?_⟩
    intro p pp d
    exact (leaf q mq).2.2 p pp
      (by rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two nz d)
      (d.trans (Nat.ordCompl_dvd (q+1) 2))
  exact product_le (fun q mq=>(base q mq).1)
    (FermatSmoothBinary.bound (j:=j) (u:=u) lo (fun q _=>e q) (fun q mq=>(base q mq).2) smooth small) lt

end FermatSparseCost

/- Quantitative estimates for repeated prime powers. Both inequalities
use the reciprocal sum of the actual support, independent of its cardinality. -/
namespace FermatKernelCost
open Finset FermatSmoothLeaves

private theorem prod_excess {S : Finset ℕ} (w : ℕ → ℚ) (hw : ∀p∈S, 1 ≤ w p) :
    (1 - ∑p∈S,(w p-1)) * (∏p∈S,w p) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p R no ih =>
    have hp := hw p (mem_insert_self _ _)
    have rest := fun q (hq : q∈R) => hw q (mem_insert_of_mem hq)
    have s := Finset.sum_nonneg (fun q hq=>sub_nonneg.mpr (rest q hq))
    have t := Finset.prod_nonneg (fun q hq=>(zero_le_one.trans (rest q hq)))
    have e := mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) (add_nonneg (sub_nonneg.mpr hp) s)) t
    rw [sum_insert no,prod_insert no]
    nlinarith only [ih rest,e]

theorem product_bound {S : Finset ℕ} {d : ℕ→ℕ} {h b : ℚ}
    (two : ∀p∈S, 2≤d p) (pos : ∀p∈S, 1≤p)
    (point : ∀p∈S,invN p≤b) (sum : (∑p∈S,invN p)≤h)
    (b0 : 0≤b) (tiny : b*h<1) :
    (∏p∈S,(1+1/(p:ℚ)^d p)) ≤ 1/(1-b*h) := by
  have invpos (p : ℕ) : 0≤ invN p := by unfold invN; positivity
  have atp (p : ℕ) (mp : p∈S) : (1:ℚ)/(p:ℚ)^d p ≤ b*invN p := by
    have pn : (1:ℚ)≤p := by exact_mod_cast pos p mp
    have pp : (0:ℚ)<p := by linarith
    calc _ ≤ 1/(p:ℚ)^2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ pn (two p mp))
         _ = invN p*invN p := by dsimp [invN]; rw [one_div_mul_one_div,pow_two]
         _ ≤ _ := mul_le_mul_of_nonneg_right (point p mp) (invpos p)
  have total : (∑p∈S,(1/(p:ℚ)^d p))≤b*h :=
    (sum_le_sum atp).trans (by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left sum b0)
  have per (p : ℕ) : (1:ℚ)≤1+1/(p:ℚ)^d p := le_add_of_nonneg_right (by positivity)
  have hyp := prod_excess (S:=S) (fun p=>1+1/(p:ℚ)^d p) (fun p _=>per p)
  simp only [add_sub_cancel_left] at hyp
  have prod0 := Finset.prod_nonneg (s:=S) (fun p _=>zero_le_one.trans (per p))
  apply (le_div_iff₀ (by linarith : 0<1-b*h)).2
  linarith only [hyp,mul_le_mul_of_nonneg_right (sub_le_sub_left total 1) prod0]

theorem pointwise {S : Finset ℕ} {h : ℚ} (sum : (∑p∈S,invN p)≤h) :
    ∀p∈S,invN p ≤ h := by
  intro p mp
  apply le_trans _ sum
  exact Finset.single_le_sum (fun r _ => by dsimp [invN]; positivity) mp

end FermatKernelCost

/- Remove the known ordinary primes before applying Adam Carter's
path-product bound to the exterior. Each chain ending on the known
support uses a different unsupplied member of that support. -/
namespace FermatExterior
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1

def weight (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def frontier (C : Finset ℕ) := C.filter (fun r=>∀v∈C,¬r∣v+1)
def oddPart (q : ℕ) := (q+1)/2^(q+1).factorization 2

theorem partition {m K K' : ℕ} {N P C : Finset ℕ} (sub : C⊆P)
    (prime : ∀p∈P,p.Prime ∧ p≠2)
    (kernel : ∀c:ℕ,c.Prime → c∣K → c∈N)
    (E : (2^m+1)*K'*(∏p∈P,(p+1))=2^(m+1)*K*∏p∈P,p)
    (cap : ℕ→ℕ) (lower : ∀c∈frontier C,2≤cap c)
    (edge : ∀p∈P,p∉C → ∀c∈frontier C,c∣p+1 → cap c≤p) :
    ∃M U : Finset ℕ, M⊆P\C ∧ U⊆P\C ∧
      (∀q∈M,∃j:ℕ,q+1=2^j) ∧
      (∀q∈U, 2∣q+1 ∧ oddPart q≠1 ∧ ∀r:ℕ,r.Prime → r≠2 → r∣q+1 → r∈N) ∧
      (∏p∈P\C,(1+1/(p:ℚ))) ≤ (∏c∈frontier C,weight (cap c))*
        (∏q∈M,weight q)*(∏q∈U,weight q) := by
  classical
  obtain ⟨cl,_,unique,_,_,_,_,_⟩ := facts prime kernel E
  obtain ⟨g,hg⟩ := exists_child N
  let X := P\C
  let L := X.filter (fun q=>g q∉X)
  let A := L.filter (fun q=>g q≠1)
  let T := L\A
  let M := T.filter (fun q=>oddPart q=1)
  let U := T\M
  have xp {p : ℕ} (mp : p∈X) : p∈P := (mem_sdiff.mp mp).1
  have lp {q : ℕ} (mq : q∈L) : q∈X := (mem_filter.mp mq).1
  have tL {q : ℕ} (mq : q∈T) : q∈L := (mem_sdiff.mp mq).1
  have mT {q : ℕ} (mq : q∈M) : q∈T := (mem_filter.mp mq).1
  have uT {q : ℕ} (mq : q∈U) : q∈T := (mem_sdiff.mp mq).1
  have gn {q : ℕ} (gx : g q∈X) : g q≠1 := by
    intro eq
    exact Nat.not_prime_one (eq ▸ (prime _ (xp gx)).1)
  have win (k : ℕ) (lo : 2≤k) : 1≤weight k := by
    have h : (2:ℚ)≤k := by exact_mod_cast lo
    dsimp [weight]
    apply (le_div_iff₀ (by linarith)).2
    linarith
  have path := path_bound g weight X.card X rfl (fun q mq=>(prime q (xp mq)).1.pos)
    (fun q mq gx=>by
      have gc := (hg q).2.2.1 (gn gx)
      have z := two_mul_le gc.1 gc.2.1 (prime q (xp mq)).1 (prime q (xp mq)).2 (hg q).1
      have := gc.1.two_le
      omega)
    (fun q mq r mr gx eq=>by
      have gc := (hg q).2.2.1 (gn gx)
      exact unique _ gc.1 gc.2.1 gc.2.2 q (xp mq) r (xp mr) (hg q).1 (eq ▸ (hg r).1))
    (fun q mq=>one_add_le_B (prime q (xp mq)).1.two_le)
    (fun q mq gx=>by
      have gc := (hg q).2.2.1 (gn gx)
      exact B_step gc.1.two_le (two_mul_le gc.1 gc.2.1 (prime q (xp mq)).1 (prime q (xp mq)).2 (hg q).1))
  have border {q : ℕ} (mq : q∈A) : g q∈frontier C := by
    obtain ⟨ql,ne⟩ := mem_filter.mp mq
    have xpq := xp (lp ql)
    have gc := (hg q).2.2.1 ne
    have base := cl _ gc.1 gc.2.1 gc.2.2 q xpq (hg q).1
    have inC : g q∈C := by
      by_contra no
      exact (mem_filter.mp ql).2 (mem_sdiff.mpr ⟨base,no⟩)
    refine mem_filter.mpr ⟨inC,?_⟩
    intro v mv div
    have same := unique _ gc.1 gc.2.1 gc.2.2 q xpq v (sub mv) (hg q).1 div
    exact (mem_sdiff.mp (lp ql)).2 (same ▸ mv)
  have inj : Set.InjOn g A := by
    intro q mq r mr eq
    have gc := (hg q).2.2.1 (mem_filter.mp mq).2
    exact unique _ gc.1 gc.2.1 gc.2.2 q (xp (lp (mem_filter.mp mq).1))
      r (xp (lp (mem_filter.mp mr).1)) (hg q).1 (eq ▸ (hg r).1)
  have ai : A.image g ⊆ frontier C := by
    intro r mr
    obtain ⟨q,mq,rfl⟩ := mem_image.mp mr
    exact border mq
  have bnd : (∏q∈A,weight q)≤∏c∈frontier C,weight (cap c) := by
    calc _ ≤ ∏q∈A,weight (cap (g q)) := by
           refine prod_le_prod (fun q mq=>(zero_le_one.trans (win q (prime q (xp (lp (mem_filter.mp mq).1))).1.two_le))) ?_
           intro q mq
           have qx := lp (mem_filter.mp mq).1
           exact B_anti (lower _ (border mq)) (edge q (xp qx) (mem_sdiff.mp qx).2 _ (border mq) (hg q).1)
         _ = ∏r∈A.image g,weight (cap r) := (prod_image (f:=fun r=>weight (cap r)) inj).symm
         _ ≤ _ := prod_le_prod_of_subset_of_one_le ai
           (fun r mr=>zero_le_one.trans (win _ (lower r (ai mr)))) (fun r mr _=>win _ (lower r mr))
  have gone {q : ℕ} (mq : q∈T) : g q=1 := by
    by_contra bad
    exact (mem_sdiff.mp mq).2 (mem_filter.mpr ⟨tL mq,bad⟩)
  have nz (q : ℕ) (mq : q∈T) : 0≤weight q := zero_le_one.trans (win q (prime q (xp (lp (tL mq)))).1.two_le)
  refine ⟨M,U,fun q mq=>lp (tL (mT mq)),fun q mq=>lp (tL (uT mq)),?_,?_,?_⟩
  · intro q mq
    refine ⟨(q+1).factorization 2,?_⟩
    have eq := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    change 2^(q+1).factorization 2 * oddPart q=q+1 at eq
    simpa only [(mem_filter.mp mq).2,mul_one] using eq.symm
  · intro q mq
    have pm := prime q (xp (lp (tL (uT mq))))
    have od := pm.1.eq_two_or_odd.resolve_left pm.2
    refine ⟨by omega,fun eq=>(mem_sdiff.mp mq).2 (mem_filter.mpr ⟨uT mq,eq⟩),(hg q).2.1 (gone (uT mq))⟩
  · have sA : A⊆L := filter_subset _ _
    have sM : M⊆T := filter_subset _ _
    have s1 := prod_sdiff sA (f:=weight)
    have s2 := prod_sdiff sM (f:=weight)
    change (∏p∈X,(1+1/(p:ℚ)))≤_
    calc _ ≤ ∏q∈L,weight q := path
         _ = (∏q∈A,weight q)*(∏q∈M,weight q)*(∏q∈U,weight q) := by
           change (∏q∈T,weight q)*(∏q∈A,weight q)=∏q∈L,weight q at s1
           change (∏q∈U,weight q)*(∏q∈M,weight q)=∏q∈T,weight q at s2
           rw [←s1,←s2]; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bnd
           (prod_nonneg (fun q mq=>nz q (mT mq)))) (prod_nonneg (fun q mq=>nz q (uT mq)))

end FermatExterior

/- A quantitative exterior bound with exact abundances on the known core,
an individual lower bound for each unspent core vertex, and two tail factors. -/
namespace FermatExterior
open Finset FermatSmoothLeaves OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem upper {m K K' e : ℕ} {N P C : Finset ℕ} {h : ℚ} (sub : C⊆P)
    (prime : ∀p∈P,p.Prime ∧ p≠2)
    (kernel : ∀c:ℕ,c.Prime → c∣K → c∈N)
    (E : (2^m+1)*K'*(∏p∈P,(p+1))=2^(m+1)*K*∏p∈P,p)
    (cap : ℕ→ℕ) (lower : ∀c∈frontier C,2≤cap c)
    (edge : ∀p∈P,p∉C → ∀c∈frontier C,c∣p+1 → cap c≤p)
    (res : ∀q∈P\C, q%3=1)
    (he : 2≤e) (mers : ∀q∈P\C,∀j:ℕ,q+1=2^j → e≤j ∧ j%2=1)
    (harm : (∑p∈N,invN p)≤h) (small : h<1) (tiny : 4/3*h/(1-h)<1)
    (mSmall : 8/(3*((2:ℚ)^e-2))<1) :
    (∏p∈P,(1+1/(p:ℚ))) ≤
      (∏p∈C,(1+1/(p:ℚ)))*(∏c∈frontier C,weight (cap c))*
      (1/(1-8/(3*((2:ℚ)^e-2))))*(1/(1-4/3*h/(1-h))) := by
  obtain ⟨M,U,mx,ux,powers,other,ub⟩ := partition sub prime kernel E cap lower edge
  have qprime {q : ℕ} (mq : q∈P\C) := (prime q (mem_sdiff.mp mq).1).1
  have mers' (q : ℕ) (mq : q∈M) : ∃j:ℕ,e≤j ∧ j%2=1 ∧ q+1=2^j := by
    obtain ⟨j,pow⟩ := powers q mq
    obtain ⟨ge,od⟩ := mers q (mx mq) j pow
    exact ⟨j,ge,od,pow⟩
  have tail := FermatMersenneTail.mersenne_excess_sum he mers'
  have mb := FermatLeafWeights.product_le (L:=M) (fun q mq=>(qprime (mx mq)).one_lt)
    (le_trans (Finset.sum_le_sum (fun q mq=>by
      have size : (1:ℚ)<q := by exact_mod_cast (qprime (mx mq)).one_lt
      apply div_le_div_of_nonneg_left (by norm_num) (by linarith : 0<(q:ℚ)-1) (by linarith : (q:ℚ)-1≤q+1))) tail) mSmall
  let H := ∑p∈N,invN p
  have nonneg : 0≤H := Finset.sum_nonneg (fun p _=>by dsimp [invN]; positivity)
  have hl : H<1 := harm.trans_lt small
  have ratio : H/(1-H)≤h/(1-h) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    nlinarith only [harm]
  have d : (4:ℚ)/3*(H/(1-H))≤4/3*h/(1-h) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ratio (by norm_num)
  have upperU := FermatSparseCost.nonmersenne
    (fun q (mq:q∈U)=>⟨(qprime (ux mq)).one_lt,res q (ux mq)⟩)
    other hl (d.trans_lt tiny)
  have mu : (∏q∈U,weight q)≤1/(1-4/3*h/(1-h)) :=
    upperU.trans (one_div_le_one_div_of_le (by linarith) (sub_le_sub_left d 1))
  have posW (q : ℕ) (lo : 2≤q) : 0≤weight q := by
    have hq : (2:ℚ)≤q := by exact_mod_cast lo
    exact div_nonneg (by positivity) (by linarith)
  have mb0 : 0≤1/(1-8/(3*((2:ℚ)^e-2))) := one_div_nonneg.mpr (by linarith)
  have core0 := Finset.prod_nonneg (s:=C) (fun p _=>show 0≤1+1/(p:ℚ) by positivity)
  have front0 := Finset.prod_nonneg (s:=frontier C) (fun q mq=>posW _ (lower q mq))
  have outside := ub.trans (mul_le_mul (mul_le_mul_of_nonneg_left mb front0) mu
    (Finset.prod_nonneg (s:=U) (fun q mq=>posW q (qprime (ux mq)).two_le)) (mul_nonneg front0 mb0))
  have split := Finset.prod_sdiff sub (f:=fun p:ℕ=>1+1/(p:ℚ))
  calc _ = (∏p∈C,(1+1/(p:ℚ)))*(∏p∈P\C,(1+1/(p:ℚ))) := by rw [←split,mul_comm]
       _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left outside core0

theorem normalized {m K K' : ℕ} {P : Finset ℕ} (kpos : 0<K)
    (prime : ∀p∈P,p.Prime) (E : (2^m+1)*K'*(∏p∈P,(p+1))=2^(m+1)*K*∏p∈P,p) :
    (1+1/(2:ℚ)^m)*((K':ℚ)/K)*(∏p∈P,(1+1/(p:ℚ)))=2 := by
  have k : (0:ℚ)<K := by exact_mod_cast kpos
  have pos : 0<(∏p∈P,(p:ℚ)) := prod_pos (fun p hp=>by exact_mod_cast (prime p hp).pos)
  have ratio : (∏p∈P,(1+1/(p:ℚ)))=(∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine prod_congr rfl (fun p hp=>?_ )
    have p0 : (p:ℚ)≠0 := by exact_mod_cast (prime p hp).ne_zero
    field_simp
  have eq : ((2:ℚ)^m+1)*K'*(∏p∈P,((p:ℚ)+1))=2^(m+1)*K*∏p∈P,(p:ℚ) := by
    have eq := congrArg (fun t : ℕ=>(t:ℚ)) E
    push_cast at eq
    exact eq
  have b : (2:ℚ)^m≠0 := by positivity
  rw [ratio]
  field_simp [k.ne',pos.ne',b]
  rw [pow_succ] at eq
  linear_combination eq

end FermatExterior

/- Specialize the normalized balance and the repeated-abundance estimate
to the exact repeated odd prime support of a unitary perfect number. -/
namespace FermatActualExterior
open Finset FermatExterior FermatSmoothLeaves OMA.R_Erdos1052_erdos_1052_R1_H2_R1

def ordinary (n : ℕ) (S : Finset ℕ) := (n.primeFactors.erase 2).filter (fun p=>p∉S)
def powers (n : ℕ) (S : Finset ℕ) := ∏r∈S,r^n.factorization r
def shifted (n : ℕ) (S : Finset ℕ) := ∏r∈S,(1+r^n.factorization r)

theorem balance {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) :
    (2^n.factorization 2+1)*shifted n S*(∏p∈ordinary n S,(p+1))=
       2^(n.factorization 2+1)*powers n S*∏p∈ordinary n S,p := by
  have eq : (n.primeFactors.erase 2).filter (fun p=>p∈S)=S := by
    ext p
    constructor
    · intro h
      exact (mem_filter.mp h).2
    · intro h
      obtain ⟨pr,odd,dvd⟩ := (spec p).mp h
      have dv : p∣p^2 := dvd_pow_self p (by decide)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨odd,Nat.mem_primeFactors.mpr ⟨pr,dv.trans dvd,hn.2.ne'⟩⟩,h⟩
  have hs (p : ℕ) (m : p∈n.primeFactors) (p2 : p≠2) (out : p∉S) : n.factorization p=1 := by
    have prime := Nat.prime_of_mem_primeFactors m
    have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors m)
    by_contra! ne
    exact out ((spec p).mpr ⟨prime,p2,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  simpa only [ordinary,shifted,powers,eq] using kernel_balance hn two hs

theorem prime {n : ℕ} {S : Finset ℕ} {p : ℕ} (mem : p∈ordinary n S) : p.Prime ∧ p≠2 :=
  ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp mem).1),ne_of_mem_erase (mem_filter.mp mem).1⟩

theorem kernel {n : ℕ} {S : Finset ℕ} (spec : ∀p:ℕ,p∈S → p.Prime) {q : ℕ}
    (qp : q.Prime) (dv : q∣powers n S) : q∈S := by
  obtain ⟨r,mr,dr⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp dv
  rwa [(Nat.prime_dvd_prime_iff_eq qp (spec r mr)).mp (qp.dvd_of_dvd_pow dr)]

theorem coefficient {n : ℕ} {S : Finset ℕ} {h : ℚ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (harm : (∑r∈S,invN r)≤h) (tiny : h^2<1) :
    (shifted n S:ℚ)/(powers n S:ℚ) ≤ 1/(1-h*h) := by
  have pr (p : ℕ) (mp : p∈S) := ((spec p).mp mp).1
  have pos (p : ℕ) (mp : p∈S) : (0:ℚ)<p := by exact_mod_cast (pr p mp).pos
  have e2 (p : ℕ) (mp : p∈S) : 2≤n.factorization p :=
    ((pr p mp).pow_dvd_iff_le_factorization hn.2.ne').mp ((spec p).mp mp).2.2
  have H0 : 0≤h := (sum_nonneg (fun p (_:p∈S)=>by dsimp [invN]; positivity)).trans harm
  have bound := FermatKernelCost.product_bound e2 (fun p mp=>(pr p mp).one_lt.le)
    (FermatKernelCost.pointwise harm) harm H0 (by simpa only [pow_two] using tiny)
  dsimp only [shifted,powers]
  push_cast
  rw [← Finset.prod_div_distrib]
  apply le_trans _ bound
  exact le_of_eq (prod_congr rfl (fun p mp=>by
    have hne := (pow_pos (pos p mp) (n.factorization p)).ne'
    field_simp
    ring))

theorem small_excess {n : ℕ} {S C : Finset ℕ} {h : ℚ} {e : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (sub : C⊆ordinary n S)
    (cap : ℕ→ℕ) (lower : ∀c∈frontier C,2≤cap c)
    (edge : ∀p∈ordinary n S,p∉C → ∀c∈frontier C,c∣p+1 → cap c≤p)
    (res : ∀q∈ordinary n S\C,q%3=1)
    (he : 2≤e) (mers : ∀q∈ordinary n S\C,∀j:ℕ,q+1=2^j → e≤j ∧ j%2=1)
    (harm : (∑p∈S,invN p)≤h) (small : h<1) (h2 : h^2<1)
    (tiny : 4/3*h/(1-h)<1) (mSmall : 8/(3*((2:ℚ)^e-2))<1) :
    2 ≤ (1+1/(2:ℚ)^n.factorization 2)*(1/(1-h*h))*
      ((∏p∈C,(1+1/(p:ℚ)))*(∏c∈frontier C,weight (cap c))*
      (1/(1-8/(3*((2:ℚ)^e-2))))*(1/(1-4/3*h/(1-h)))) := by
  let P := ordinary n S
  have E := balance hn two spec
  have kp : 0<powers n S := Finset.prod_pos (fun r mr=>pow_pos ((spec r).mp mr).1.pos _)
  have sum := FermatExterior.upper sub (fun p mp=>prime mp)
    (fun _ pr d=>kernel (fun p mp=>((spec p).mp mp).1) pr d) E cap lower edge res he mers harm small tiny mSmall
  have norm := FermatExterior.normalized kp (fun p (mp:p∈P)=>(prime mp).1) E
  have h0 : 0≤(1/(1-h*h):ℚ) := one_div_nonneg.mpr (by nlinarith only [h2])
  apply le_trans (le_of_eq norm.symm)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (coefficient hn spec harm h2) (by positivity)) sum
    (prod_nonneg (fun p _=>by positivity)) (mul_nonneg (by positivity) h0)

end FermatActualExterior

/- Extend the published 49468 gap in the 7933 and 19423 family to a
complete list of possible ordinary divisors up to ten million. Each
excluded divisor is rejected by one of seven explicit composite
witnesses. No primality test for a large integer is needed. -/

namespace FermatBand7933
open Finset

def core : Finset ℕ := {3,5,7,19,31,223,607,3967,7933,19423}
def optional : Finset ℕ := {63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657}
def blocked : Finset ℕ := {3,5,7,19,31,607,3967}
def front : Finset ℕ := {223,7933,19423}
def options : Finset ℕ := {1,223,7933,19423,63463,131071,155383,524287,1015423,1048573,
  1769059,4194271,4331329,8123383,8662657}

private theorem index_cert : ∀j : Fin 24,∀v∈options,
    let p := 2^j.val*v-1
    49468≤p → p≤10000000 → p%3=1 →
    p∈optional ∨ ∃d∈({5,7,11,13,17,47,89}:Finset ℕ),1<d ∧ d<p ∧ d∣p := by
  decide +kernel

private theorem odd_part {D : Finset ℕ} (incl : D⊆front∪optional)
    (bound : ∏r∈D,r≤5000000) : (∏r∈D,r)∈options := by
  by_cases big : ∃q∈D,q∈optional
  · obtain ⟨q,mq,oq⟩ := big
    have lo : 63463≤q := (by decide : ∀s∈optional,63463≤ s) q oq
    have base : ∀r∈D,223≤r := fun r mr =>
      (by decide : ∀s∈front∪optional,223≤ s) r (incl mr)
    have only : D={q} := by
      ext r
      constructor
      · intro mr
        apply mem_singleton.mpr
        by_contra ne
        have sub : ({r,q}:Finset ℕ)⊆D := by
          intro x hx
          simp only [mem_insert,mem_singleton] at hx
          rcases hx with rfl|rfl <;> assumption
        have le := Finset.prod_le_prod_of_subset_of_one_le (f:=fun j:ℕ=>j) sub
          (fun j _ => Nat.zero_le _) (fun j mj _ => (by have := base j mj; omega))
        rw [prod_pair ne] at le
        have lim := (Nat.mul_le_mul (base r mr) lo).trans (le.trans bound)
        omega
      · intro m
        exact (mem_singleton.mp m) ▸ mq
    rw [only,prod_singleton]
    exact (by decide : optional⊆options) oq
  · have sub : D⊆front := by
      intro r mr
      exact (mem_union.mp (incl mr)).resolve_right (fun ro=>big ⟨r,mr,ro⟩)
    have cert : ∀s∈front.powerset,(∏r∈s,r)≤5000000 → (∏r∈s,r)∈options := by decide +kernel
    exact cert D (mem_powerset.mpr sub) bound

theorem cover {P : Finset ℕ} (base : core⊆P)
    (primes : ∀p∈P,p.Prime ∧ p≠2 ∧ p≤10000000)
    (gap : ∀p∈P,p < 49468 → p∈core)
    (res : ∀p∈P,49468≤p → p%3=1)
    (closed : ∀p∈P,∀r∈(p+1).primeFactors.erase 2,r∈P ∧ (p+1).factorization r=1)
    (unique : ∀r∈P,∀p∈P,∀q∈P,r∣p+1 → r∣q+1 → p=q) : P⊆core∪optional := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro mp
    by_cases low : p < 49468
    · exact mem_union_left _ (gap p mp low)
    have above : 49468≤p := by omega
    obtain ⟨pp,p2,cap⟩ := primes p mp
    let D := (p+1).primeFactors.erase 2
    have ep : 2∣p+1 := (pp.odd_of_ne_two p2).add_one.two_dvd
    have m2 : 2∈(p+1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,ep,by omega⟩
    have incl : D⊆front∪optional := by
      intro r mr
      obtain ⟨rp,r2,_⟩ := primes r (closed p mp r mr).1
      have rd := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase mr)
      have dr := ((Nat.coprime_primes Nat.prime_two rp).mpr r2.symm).mul_dvd_of_dvd_of_dvd ep rd
      have less := Nat.le_of_dvd (by omega : 0 < p+1) dr
      have known := ih r (by have := rp.two_le; omega) (closed p mp r mr).1
      rcases mem_union.mp known with small|other
      · by_cases used : r∈blocked
        · have already : ∀s∈blocked,∃v∈core,s∣v+1 := by decide +kernel
          obtain ⟨v,mv,dv⟩ := already r used
          have eq := unique r (closed p mp r mr).1 p mp v (base mv) rd dv
          have vlow := (by decide : ∀v∈core,v < 49468) v mv
          omega
        · have partition : ∀s∈core,s∉blocked → s∈front := by decide +kernel
          exact mem_union_left _ (partition r small used)
      · exact mem_union_right _ other
    let k := (p+1).factorization 2
    let d := ∏r∈D,r
    have fac : p+1=2^k*d := by
      calc p+1=∏r∈(p+1).primeFactors,r^(p+1).factorization r :=
              Nat.prod_primeFactors_pow_factorization (by omega)
           _=2^k*∏r∈D,r^(p+1).factorization r :=
              (Finset.mul_prod_erase _ (fun r=>r^(p+1).factorization r) m2).symm
           _=2^k*d := by
              congr 1
              exact prod_congr rfl (fun r mr=>by rw [(closed p mp r mr).2,pow_one])
    have kp : 0 < k := Nat.prime_two.factorization_pos_of_dvd (by omega) ep
    have dp : 0 < d := by
      by_contra! h
      have e : d=0 := by omega
      rw [e,mul_zero] at fac
      omega
    have b2 : 2≤2^k := Nat.pow_le_pow_right (by decide : 0 < 2) kp
    have top : d≤5000000 := by
      have le := Nat.mul_le_mul_right d b2
      rw [←fac] at le
      omega
    have kle : k < 24 := by
      by_contra! h
      have le := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
        (Nat.le_mul_of_pos_right (2^k) dp)
      rw [←fac] at le
      norm_num at le
      omega
    have me := odd_part incl top
    have cp := index_cert ⟨k,kle⟩ d me
    change 49468≤2^k*d-1 → 2^k*d-1≤10000000 → (2^k*d-1)%3=1 →
      2^k*d-1∈optional ∨ ∃j∈({5,7,11,13,17,47,89}:Finset ℕ),1<j ∧ j<2^k*d-1 ∧ j∣2^k*d-1 at cp
    rw [←fac,Nat.add_sub_cancel] at cp
    rcases cp above cap (res p mp above) with mem|⟨j,_,jh,jl,jd⟩
    · exact mem_union_right _ mem
    · rcases (Nat.dvd_prime pp).mp jd with h|h <;> omega

end FermatBand7933

/- Exact finite abundance calculation for the 7933--19423 family.
The nine possible extra primes fall into 512 subsets. The three
divisibility implications and two exclusivity constraints below suffice
for this estimate. The factors following the frontier product allow
all odd Mersenne exponents from 25 onwards and a further multiplier
of 1.0000007. -/
namespace FermatBandCap7933
open Finset FermatBand7933 FermatExterior

def abundance (C : Finset ℕ) : ℚ := ∏p∈C,(1+1/(p:ℚ))
def Compatible (C : Finset ℕ) : Prop :=
  (8123383∈C → 1015423∈C) ∧ (4194271∈C → 131071∈C) ∧
  (1048573∈C → 524287∈C) ∧ ¬(63463∈C ∧ 1015423∈C) ∧
  ¬(155383∈C ∧ 8662657∈C)

theorem compatible {C : Finset ℕ} (base : core⊆C)
    (closed : ∀p∈C,∀r∈(p+1).primeFactors.erase 2,r∈C)
    (unique : ∀r∈C,∀p∈C,∀q∈C,r∣p+1 → r∣q+1 → p=q) : Compatible C := by
  refine ⟨fun m=>closed _ m _ (by decide +kernel),fun m=>closed _ m _ (by decide +kernel),
    fun m=>closed _ m _ (by decide +kernel),?_,?_⟩
  · rintro ⟨m,n⟩
    have eq := unique 7933 (base (by decide)) _ m _ n (by decide) (by decide)
    exact (by decide : (63463:ℕ)≠1015423) eq
  · rintro ⟨m,n⟩
    have eq := unique 19423 (base (by decide)) _ m _ n (by decide) (by decide)
    exact (by decide : (155383:ℕ)≠8662657) eq

end FermatBandCap7933

/- The next ordinary supplier of 8662657 is either 17325313 or at least
69301255. Including 17325313 as a separate vertex gives a common deficit
exceeding 1.35 parts per million on all compatible states. -/
namespace FermatDeepCap7933
open Finset FermatBand7933 FermatExterior FermatBandCap7933

def extra := insert 17325313 optional
def usable := front∪extra
def floor (c : ℕ) : ℕ :=
  if c=131071 then 67108351 else if c=524287 then 16777183 else
  if c=4194271 then 33554167 else if c=8662657 then 69301255 else 100000000

def boundary (C : Finset ℕ) : ℚ := ∏r∈frontier C,weight (floor r)
def Fit (C : Finset ℕ) : Prop := Compatible C ∧ (17325313∈C → 8662657∈C)
def Good (C : Finset ℕ) : Prop := Fit C → abundance C<2 →
  abundance C*boundary C*(1/(1-8/(3*((2:ℚ)^31-2))))*(100000135/100000000)<2

private instance (C : Finset ℕ) : Decidable (Good C) := by
  unfold Good Fit Compatible
  infer_instance

private def low : Finset ℕ := {63463,131071,155383,524287,1015423}
private def high : Finset ℕ := {1048573,4194271,8123383,8662657,17325313}

private theorem row0 : ∀H∈high.powerset,Good (core∪(∅:Finset ℕ)∪H) := by
  decide +kernel

private theorem row1 : ∀H∈high.powerset,Good (core∪({63463}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row2 : ∀H∈high.powerset,Good (core∪({131071}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row3 : ∀H∈high.powerset,Good (core∪({63463,131071}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row4 : ∀H∈high.powerset,Good (core∪({155383}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row5 : ∀H∈high.powerset,Good (core∪({63463,155383}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row6 : ∀H∈high.powerset,Good (core∪({131071,155383}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row7 : ∀H∈high.powerset,Good (core∪({63463,131071,155383}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row8 : ∀H∈high.powerset,Good (core∪({524287}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row9 : ∀H∈high.powerset,Good (core∪({63463,524287}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row10 : ∀H∈high.powerset,Good (core∪({131071,524287}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row11 : ∀H∈high.powerset,Good (core∪({63463,131071,524287}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row12 : ∀H∈high.powerset,Good (core∪({155383,524287}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row13 : ∀H∈high.powerset,Good (core∪({63463,155383,524287}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row14 : ∀H∈high.powerset,Good (core∪({131071,155383,524287}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row15 : ∀H∈high.powerset,Good (core∪({63463,131071,155383,524287}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row16 : ∀H∈high.powerset,Good (core∪({1015423}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row17 : ∀H∈high.powerset,Good (core∪({63463,1015423}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row18 : ∀H∈high.powerset,Good (core∪({131071,1015423}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row19 : ∀H∈high.powerset,Good (core∪({63463,131071,1015423}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row20 : ∀H∈high.powerset,Good (core∪({155383,1015423}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row21 : ∀H∈high.powerset,Good (core∪({63463,155383,1015423}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row22 : ∀H∈high.powerset,Good (core∪({131071,155383,1015423}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row23 : ∀H∈high.powerset,Good (core∪({63463,131071,155383,1015423}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row24 : ∀H∈high.powerset,Good (core∪({524287,1015423}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row25 : ∀H∈high.powerset,Good (core∪({63463,524287,1015423}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row26 : ∀H∈high.powerset,Good (core∪({131071,524287,1015423}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row27 : ∀H∈high.powerset,Good (core∪({63463,131071,524287,1015423}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row28 : ∀H∈high.powerset,Good (core∪({155383,524287,1015423}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row29 : ∀H∈high.powerset,Good (core∪({63463,155383,524287,1015423}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row30 : ∀H∈high.powerset,Good (core∪({131071,155383,524287,1015423}:Finset ℕ)∪H) := by
  decide +kernel

private theorem row31 : ∀H∈high.powerset,Good (core∪({63463,131071,155383,524287,1015423}:Finset ℕ)∪H) := by
  decide +kernel

private theorem assemble {L H : Finset ℕ} (mL : L∈low.powerset) (mH : H∈high.powerset) :
    Good (core∪L∪H) := by
  have table : low.powerset ⊆ {∅,{63463},{131071},{63463,131071},{155383},{63463,155383},{131071,155383},{63463,131071,155383},{524287},{63463,524287},{131071,524287},{63463,131071,524287},{155383,524287},{63463,155383,524287},{131071,155383,524287},{63463,131071,155383,524287},{1015423},{63463,1015423},{131071,1015423},{63463,131071,1015423},{155383,1015423},{63463,155383,1015423},{131071,155383,1015423},{63463,131071,155383,1015423},{524287,1015423},{63463,524287,1015423},{131071,524287,1015423},{63463,131071,524287,1015423},{155383,524287,1015423},{63463,155383,524287,1015423},{131071,155383,524287,1015423},{63463,131071,155383,524287,1015423}} := by decide +kernel
  have hm := table mL
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · subst L
    exact row0 H mH
  · subst L
    exact row1 H mH
  · subst L
    exact row2 H mH
  · subst L
    exact row3 H mH
  · subst L
    exact row4 H mH
  · subst L
    exact row5 H mH
  · subst L
    exact row6 H mH
  · subst L
    exact row7 H mH
  · subst L
    exact row8 H mH
  · subst L
    exact row9 H mH
  · subst L
    exact row10 H mH
  · subst L
    exact row11 H mH
  · subst L
    exact row12 H mH
  · subst L
    exact row13 H mH
  · subst L
    exact row14 H mH
  · subst L
    exact row15 H mH
  · subst L
    exact row16 H mH
  · subst L
    exact row17 H mH
  · subst L
    exact row18 H mH
  · subst L
    exact row19 H mH
  · subst L
    exact row20 H mH
  · subst L
    exact row21 H mH
  · subst L
    exact row22 H mH
  · subst L
    exact row23 H mH
  · subst L
    exact row24 H mH
  · subst L
    exact row25 H mH
  · subst L
    exact row26 H mH
  · subst L
    exact row27 H mH
  · subst L
    exact row28 H mH
  · subst L
    exact row29 H mH
  · subst L
    exact row30 H mH
  · subst L
    exact row31 H mH

theorem cap {C : Finset ℕ} (base : core⊆C) (sub : C⊆core∪extra)
    (edges : Fit C) (proper : abundance C < 2) :
    abundance C*boundary C*(1/(1-8/(3*((2:ℚ)^31-2))))*(100000135/100000000)<2 := by
  let L := C∩low
  let H := C∩high
  have split : extra=low∪high := by decide
  have eq : C=core∪L∪H := by
    ext p
    simp only [L,H,mem_union,mem_inter]
    constructor
    · intro mp
      rcases mem_union.mp (sub mp) with mc|mo
      · exact Or.inl (Or.inl mc)
      · rw [split] at mo
        rcases mem_union.mp mo with ml|mh
        · exact Or.inl (Or.inr ⟨mp,ml⟩)
        · exact Or.inr ⟨mp,mh⟩
    · rintro ((h|h)|h)
      · exact base h
      · exact h.1
      · exact h.1
  have ml : L⊆low := fun _ h=>(mem_inter.mp h).2
  have mh : H⊆high := fun _ h=>(mem_inter.mp h).2
  have row := assemble (mem_powerset.mpr ml) (mem_powerset.mpr mh)
  change Good (core∪L∪H) at row
  rw [←eq] at row
  exact row edges proper

end FermatDeepCap7933

/- The finite search stops at 100 million. Once a prime c has been
selected, the product of the remaining odd factors is at most 224215.
Two distinct usable factors have product at least 223 times 7933. -/
namespace FermatDeepSources7933
open Finset FermatBand7933 FermatDeepCap7933

private def divisors : Finset ℕ := {5,7,11,13,17,23,43,53,71,89,97,991,2693}

private def Cert (c : ℕ) : Prop := ∀u∈insert 1 usable,∀k:Fin 27,
  let p := 2^k.val*(c*u)-1
  u≠c → 0<k.val → 49468≤p → p < floor c → p%3=1 →
  p∈core∪extra ∨ ∃r∈divisors,1<r ∧ r<p ∧ r∣p

private instance (c : ℕ) : Decidable (Cert c) := by unfold Cert; infer_instance

private theorem cases_checked : ∀c∈usable,Cert c := by decide +kernel

private theorem cofactor {D : Finset ℕ} {c : ℕ} (incl : D⊆usable) (mc : c∈D)
    (small : (∏r∈D,r)≤50000000) :
    ∃u∈insert 1 usable,u≠c ∧ (∏r∈D,r)=c*u := by
  let E := D.erase c
  have floorU (r : ℕ) (mr : r∈D) : 223≤r := (by decide : ∀v∈usable,223≤v) r (incl mr)
  have m : c*(∏r∈E,r)=(∏r∈D,r) := mul_prod_erase D (fun r=>r) mc
  have tiny : (∏r∈E,r)≤224215 := by
    have a := Nat.mul_le_mul_right (∏r∈E,r) (floorU c mc)
    rw [m] at a
    omega
  by_cases occurs : E.Nonempty
  · obtain ⟨r,mr⟩ := occurs
    have er : E={r} := by
      ext s
      constructor
      · intro ms
        apply mem_singleton.mpr
        by_contra ne
        have pair : ({s,r}:Finset ℕ)⊆E := by
          intro q mq
          simp only [mem_insert,mem_singleton] at mq
          rcases mq with rfl|rfl <;> assumption
        have bound := prod_le_prod_of_subset_of_one_le (f:=fun j:ℕ=>j) pair
          (fun j _=>Nat.zero_le _) (fun j mj _=>by have := floorU j (mem_of_mem_erase mj); omega)
        rw [prod_pair ne] at bound
        have distinct : ∀i∈usable,∀j∈usable,i≠j → 1769059 ≤ i*j := by decide +kernel
        have hi := distinct s (incl (mem_of_mem_erase ms)) r (incl (mem_of_mem_erase mr)) ne
        omega
      · intro h
        exact (mem_singleton.mp h) ▸ mr
    refine ⟨r,mem_insert_of_mem (incl (mem_of_mem_erase mr)),ne_of_mem_erase mr,?_⟩
    rw [er,prod_singleton] at m
    exact m.symm
  · rw [not_nonempty_iff_eq_empty.mp occurs,prod_empty] at m
    exact ⟨1,mem_insert_self _ _,by have := floorU c mc; omega,m.symm⟩

theorem edge {p c : ℕ} (pp : p.Prime) (p2 : p≠2) (lo : 49468≤p) (res : p%3=1)
    (mc : c∈(p+1).primeFactors.erase 2) (incl : (p+1).primeFactors.erase 2⊆usable)
    (simple : ∀r∈(p+1).primeFactors.erase 2,(p+1).factorization r=1) :
    p∈core∪extra ∨ floor c≤p := by
  by_cases big : floor c≤p
  · exact Or.inr big
  left
  have floorle := (by decide : ∀r∈usable,floor r≤100000000) c (incl mc)
  let D := (p+1).primeFactors.erase 2
  let k := (p+1).factorization 2
  let d := ∏r∈D,r
  have dvd := (pp.odd_of_ne_two p2).add_one.two_dvd
  have m2 : 2∈(p+1).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd,by omega⟩
  have fac : p+1=2^k*d := by
    calc p+1=∏r∈(p+1).primeFactors,r^(p+1).factorization r :=
            Nat.prod_primeFactors_pow_factorization (by omega)
         _=2^k*∏r∈D,r^(p+1).factorization r :=
            (mul_prod_erase _ (fun r=>r^(p+1).factorization r) m2).symm
         _=2^k*d := by
            congr 1
            exact prod_congr rfl (fun r mr=>by rw [simple r mr,pow_one])
  have kp : 0<k := Nat.prime_two.factorization_pos_of_dvd (by omega) dvd
  have dp : 0<d := by
    by_contra! no
    have zero : d=0 := by omega
    rw [zero,mul_zero] at fac
    omega
  have top : d≤50000000 := by
    have le := Nat.mul_le_mul_right d (show 2≤2^k from Nat.pow_le_pow_right (by decide : 0<2) kp)
    rw [←fac] at le
    omega
  have klein : k<27 := by
    by_contra! large
    have le := (Nat.pow_le_pow_right (by decide : 0<2) large).trans (Nat.le_mul_of_pos_right (2^k) dp)
    rw [←fac] at le
    norm_num at le
    omega
  obtain ⟨u,mu,ne,hu⟩ := cofactor incl mc top
  change d=c*u at hu
  rw [hu] at fac
  have h := cases_checked c (incl mc) u mu ⟨k,klein⟩
  change u≠c → 0<k → 49468≤2^k*(c*u)-1 → 2^k*(c*u)-1 < floor c → (2^k*(c*u)-1)%3=1 →
    2^k*(c*u)-1∈core∪extra ∨ ∃r∈divisors,1<r ∧ r<2^k*(c*u)-1 ∧ r∣2^k*(c*u)-1 at h
  rw [←fac,Nat.add_sub_cancel] at h
  rcases h ne kp lo (lt_of_not_ge big) res with ok|⟨r,_,one,lt,rd⟩
  · exact ok
  · rcases (Nat.dvd_prime pp).mp rd with h|h <;> omega

end FermatDeepSources7933

/- Allow a repeated prime as small as one million. Count the optional
vertices 8123383 and 17325313 only when their respective ordinary
targets 1015423 and 8662657 are actually present. -/
namespace FermatDeepActual7933
open Finset FermatBand7933 FermatExterior FermatActualExterior
open FermatBandCap7933 (abundance Compatible compatible)
open FermatDeepCap7933 (extra usable floor boundary Fit)

def cut (n : ℕ) (S : Finset ℕ) := (ordinary n S).filter (fun p=>
  p∈core∪extra ∧ (p=8123383 → 1015423∈ordinary n S) ∧ (p=17325313 → 8662657∈ordinary n S))

private theorem one {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (mp : p∈ordinary n S) :
    n.factorization p=1 := by
  have pf := mem_of_mem_erase (mem_filter.mp mp).1
  obtain ⟨pr,p2⟩ := prime mp
  have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pf)
  have no := (mem_filter.mp mp).2
  by_contra! ne
  exact no ((spec p).mpr ⟨pr,p2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

private theorem proper {n : ℕ} {S C : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (sub : C⊆ordinary n S) :
    abundance C < 2 := by
  let P := ordinary n S
  have E := balance hn two spec
  have kp : 0<powers n S := prod_pos (fun p mp=>pow_pos ((spec p).mp mp).1.pos _)
  have kle : powers n S ≤ shifted n S := by
    apply Finset.prod_le_prod'
    intro p _
    omega
  have kp' : (0:ℚ)<powers n S := by exact_mod_cast kp
  have kr : (1:ℚ)≤(shifted n S:ℚ)/powers n S := by
    apply (le_div_iff₀ kp').mpr
    simpa only [one_mul] using (show (powers n S:ℚ) ≤ shifted n S by exact_mod_cast kle)
  have norm := FermatExterior.normalized kp (fun _ mp=>(prime mp).1) E
  have oneA (p : ℕ) : (1:ℚ)≤1+1/(p:ℚ) := le_add_of_nonneg_right (by positivity)
  have cp : abundance C≤abundance P := Finset.prod_le_prod_of_subset_of_one_le sub
    (fun p _=>zero_le_one.trans (oneA p)) (fun p _ _=>oneA p)
  have posP : 0<abundance P := prod_pos (fun p _=>zero_lt_one.trans_le (oneA p))
  have bf : (1:ℚ)<1+1/(2:ℚ)^n.factorization 2 := lt_add_of_pos_right _ (by positivity)
  have high := mul_lt_mul_of_pos_right
    (lt_of_lt_of_le bf (le_mul_of_one_le_right (by positivity) kr)) posP
  change 1*abundance P < (1+1/(2:ℚ)^n.factorization 2)*((shifted n S:ℚ)/powers n S)*abundance P at high
  rw [one_mul] at high
  exact cp.trans_lt (high.trans_eq norm)

private theorem mersenne {q j : ℕ} (qp : q.Prime) (floor : 10000000<q)
    (res : q%3=1) (power : q+1=2^j) : 26≤j ∧ j%2=1 := by
  have odd : j%2=1 := by
    by_contra! no
    have e : j=2*(j/2) := by omega
    have h : (2^2)^(j/2)≡1 [MOD 3] := by
      simpa only [one_pow] using (show 2^2≡1 [MOD 3] by decide).pow (j/2)
    rw [←pow_mul,←e,←power] at h
    change (q+1)%3=1%3 at h
    omega
  refine ⟨?_,odd⟩
  by_contra! bad
  by_cases eq : j=25
  · rw [eq] at power
    have v : q=33554431 := by norm_num at power; omega
    have dvd : 31∣q := v ▸ (show 31∣33554431 by decide)
    rcases (Nat.dvd_prime qp).mp dvd with h|h <;> omega
  · have le : j≤23 := by omega
    have small := Nat.pow_le_pow_right (by decide : 0<2) le
    rw [←power] at small
    norm_num at small
    omega


private theorem twice {p r : ℕ} (pp : p.Prime) (p2 : p≠2) (rp : r.Prime) (r2 : r≠2)
    (rd : r∣p+1) : 2*r∣p+1 :=
  ((Nat.coprime_primes Nat.prime_two rp).mpr r2.symm).mul_dvd_of_dvd_of_dvd
    ((pp.odd_of_ne_two p2).add_one.two_dvd) rd


private theorem fixed_factors : ∀u∈core∪extra,∀r∈(u+1).primeFactors.erase 2,
    r≤900000 ∨ (u=8123383 ∧ r=1015423) ∨ (u=17325313 ∧ r=8662657) := by decide +kernel

theorem window {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (large : ∀p∈S,1000000≤p)
    (base : core⊆ordinary n S) (gap : ∀p∈ordinary n S,p < 49468 → p∈core)
    (res : ∀p∈ordinary n S,49468≤p → p%3=1) :
    let C := cut n S
    C⊆ordinary n S ∧ (∀c∈frontier C,2≤floor c) ∧
    (∀p∈ordinary n S,p∉C → ∀c∈frontier C,c∣p+1 → floor c≤p) ∧
    (∀q∈ordinary n S\C,q%3=1) ∧
    (∀q∈ordinary n S\C,∀j:ℕ,q+1=2^j → 31≤j ∧ j%2=1) ∧
    abundance C*boundary C*(1/(1-8/(3*((2:ℚ)^31-2))))*(100000135/100000000)<2 := by
  let P := ordinary n S
  let C := cut n S
  let factors := fun p : ℕ=>(p+1).primeFactors.erase 2
  let J := P.filter (fun p=>p≤10000000 ∧ ∀r∈factors p,r≤900000 ∨ r∈C)
  have sub : C⊆P := filter_subset _ _
  have listed : C⊆core∪extra := fun p mp=>(mem_filter.mp mp).2.1
  have plain (p : ℕ) (m : p∈P) (lst : p∈core∪extra) (x : p≠8123383) (y : p≠17325313) : p∈C :=
    mem_filter.mpr ⟨m,lst,fun h=>False.elim (x h),fun h=>False.elim (y h)⟩
  have baseC : core⊆C := by
    intro p mp
    have h := (by decide : ∀p∈core,p≤19423) p mp
    exact plain p (base mp) (mem_union_left _ mp) (by omega) (by omega)
  have normalFactors (p : ℕ) (mp : p∈C) (r : ℕ) (mr : r∈factors p) : r≤900000 ∨ r∈C := by
    rcases fixed_factors p (listed mp) r mr with low|⟨x,y⟩|⟨x,y⟩
    · exact Or.inl low
    · subst r
      exact Or.inr (plain _ ((mem_filter.mp mp).2.2.1 x) (by decide) (by decide) (by decide))
    · subst r
      exact Or.inr (plain _ ((mem_filter.mp mp).2.2.2 x) (by decide) (by decide) (by decide))
  have baseJ : core⊆J := by
    intro p mp
    exact mem_filter.mpr ⟨base mp,(by decide : ∀p∈core,p≤10000000) p mp,normalFactors p (baseC mp)⟩
  have smallJ (p : ℕ) (mp : p∈P) (lo : p≤900000) : p∈J := by
    refine mem_filter.mpr ⟨mp,by omega,?_⟩
    intro r mr
    have rf := mem_of_mem_erase mr
    obtain ⟨pp,p2⟩ := prime mp
    have h := Nat.le_of_dvd (by omega : 0<p+1) (twice pp p2 (Nat.prime_of_mem_primeFactors rf)
      (ne_of_mem_erase mr) (Nat.dvd_of_mem_primeFactors rf))
    exact Or.inl (by omega)
  have jP : J⊆P := filter_subset _ _
  have mem (p : ℕ) (mp : p∈P) : p∈n.primeFactors := mem_of_mem_erase (mem_filter.mp mp).1
  have shift (p : ℕ) (mp : p∈P) : FermatOddSources.shift n p=p+1 := by
    simp only [FermatOddSources.shift,one hn spec mp,pow_one,add_comm]
  have smallP (p : ℕ) (pm : p∈P) (r : ℕ) (mr : r∈factors p) (low : r≤900000) : r∈P := by
    have rf := mem_of_mem_erase mr
    have rn := FermatOddSources.member hn (mem p pm) (Nat.prime_of_mem_primeFactors rf) (ne_of_mem_erase mr)
      (by simpa only [shift p pm] using Nat.dvd_of_mem_primeFactors rf)
    exact mem_filter.mpr ⟨rn,fun h=>by have := large _ h; omega⟩
  have simple (p : ℕ) (pm : p∈P) (r : ℕ) (rm : r∈P) (dr : r∣p+1) : (p+1).factorization r=1 := by
    obtain ⟨rp,r2⟩ := prime rm
    have pos := rp.factorization_pos_of_dvd (by omega : p+1≠0) dr
    by_contra! ne
    have sq := (rp.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr (by omega : 2≤(p+1).factorization r)
    have all := (show r^2∣FermatOddSources.shift n p by simpa only [shift p pm] using sq).trans
      (dvd_prod_of_mem (FermatOddSources.shift n) (mem p pm))
    rw [FermatOddSources.total hn] at all
    have cop := ((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2
    exact (mem_filter.mp rm).2 ((spec r).mpr ⟨rp,r2,cop.dvd_of_dvd_mul_left all⟩)
  have closure (p : ℕ) (mp : p∈J) (r : ℕ) (mr : r∈factors p) : r∈J ∧ (p+1).factorization r=1 := by
    have pm := jP mp
    have rf := mem_of_mem_erase mr
    have rd := Nat.dvd_of_mem_primeFactors rf
    have mj : r∈J := by
      rcases (mem_filter.mp mp).2.2 r mr with low|mc
      · exact smallJ _ (smallP p pm r mr low) low
      · obtain ⟨pp,p2⟩ := prime pm
        have b := Nat.le_of_dvd (by omega : 0<p+1) (twice pp p2 (prime (sub mc)).1 (prime (sub mc)).2 rd)
        have lim := (mem_filter.mp mp).2.1
        exact mem_filter.mpr ⟨sub mc,by omega,normalFactors r mc⟩
    exact ⟨mj,simple p pm r (jP mj) rd⟩
  have unique (r : ℕ) (mr : r∈P) (p : ℕ) (mp : p∈P) (q : ℕ) (mq : q∈P)
      (dp : r∣p+1) (dq : r∣q+1) : p=q := by
    obtain ⟨rp,r2⟩ := prime mr
    exact FermatOddSources.unique hn rp r2 (one hn spec mr) (mem p mp) (mem q mq)
      (by rwa [shift _ mp]) (by rwa [shift _ mq])
  have jList := cover baseJ (fun p mp=>⟨(prime (jP mp)).1,(prime (jP mp)).2,(mem_filter.mp mp).2.1⟩)
    (fun p mp=>gap p (jP mp)) (fun p mp=>res p (jP mp)) closure
    (fun r mr p mp q mq=>unique r (jP mr) p (jP mp) q (jP mq))
  have toC : J⊆C := by
    intro p mp
    have inc : core∪optional⊆core∪extra := by decide
    refine mem_filter.mpr ⟨jP mp,inc (jList mp),?_,?_⟩
    · rintro rfl
      exact jP (closure _ mp _ (by decide +kernel : 1015423∈(8123383+1).primeFactors.erase 2)).1
    · have low := (mem_filter.mp mp).2.1
      omega
  have closedC (p : ℕ) (mp : p∈C) (r : ℕ) (mr : r∈factors p) : r∈C := by
    rcases normalFactors p mp r mr with lo|yes
    · exact toC (smallJ r (smallP p (sub mp) r mr lo) lo)
    · exact yes
  have compat : Fit C := ⟨compatible baseC closedC
    (fun r mr p mp q mq=>unique r (sub mr) p (sub mp) q (sub mq)),fun m=>
      closedC 17325313 m 8662657 (by decide +kernel)⟩
  have outside (q : ℕ) (mq : q∈P) (no : q∉C) : 49468≤q := by
    by_contra! low
    exact no (baseC (gap _ mq low))
  have split {c : ℕ} (mc : c∈C) (unspent : c∉blocked) : c∈usable :=
    (by decide : ∀r∈core∪extra,r∉blocked → r∈usable) c (listed mc) unspent
  have used : ∀r∈blocked,∃v∈core,r∣v+1 := by decide +kernel
  refine ⟨sub,fun c mc=>(by decide : ∀r∈core∪extra,2≤floor r) c (listed (mem_filter.mp mc).1),?_,
    fun q mq=>res q (mem_sdiff.mp mq).1 (outside q (mem_sdiff.mp mq).1 (mem_sdiff.mp mq).2),?_,
    FermatDeepCap7933.cap baseC listed compat (proper hn two spec sub)⟩
  · intro p mp no c mc cd
    have cm := (mem_filter.mp mc).1
    obtain ⟨cp,c2⟩ := prime (sub cm)
    obtain ⟨pp,p2⟩ := prime mp
    have cc := split cm (fun bad=>by obtain ⟨v,mv,dv⟩ := used c bad; exact (mem_filter.mp mc).2 v (baseC mv) dv)
    by_contra! low
    have baseD := twice pp p2 cp c2 cd
    have cmin := (by decide : ∀t∈usable,223≤t) c cc
    have bnd := (by decide : ∀t∈usable,floor t≤100000000) c cc
    have all (r : ℕ) (mr : r∈factors p) : r∈C := by
      by_cases eq : r=c
      · exact eq ▸ cm
      have rp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase mr)
      have r2 := ne_of_mem_erase mr
      have dr := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase mr)
      have cop := ((Nat.coprime_primes rp Nat.prime_two).mpr r2).mul_right ((Nat.coprime_primes rp cp).mpr eq)
      have upper := Nat.le_of_dvd (by omega : 0<p+1) (cop.symm.mul_dvd_of_dvd_of_dvd baseD dr)
      have lower := Nat.mul_le_mul_right r (show 446≤2*c by omega)
      have lim : r≤900000 := by omega
      exact toC (smallJ r (smallP p mp r mr lim) lim)
    have incl : factors p⊆usable := by
      intro r mr
      apply split (all r mr)
      intro bad
      obtain ⟨v,mv,dv⟩ := used r bad
      have eq := unique r (sub (all r mr)) p mp v (base mv) (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase mr)) dv
      exact no (eq ▸ baseC mv)
    have cfac : c∈factors p := mem_erase.mpr ⟨c2,Nat.mem_primeFactors.mpr ⟨cp,cd,by omega⟩⟩
    have sz := outside p mp no
    rcases FermatDeepSources7933.edge pp p2 sz (res p mp sz) cfac incl
      (fun r mr=>simple p mp r (sub (all r mr)) (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase mr))) with list|high
    · apply no
      refine mem_filter.mpr ⟨mp,list,?_,?_⟩
      · intro eq
        rw [eq] at cd
        have only : ∀t∈usable,t∣8123383+1 → t=1015423 := by decide +kernel
        exact (only c cc cd) ▸ sub cm
      · intro eq
        rw [eq] at cd
        have only : ∀t∈usable,t∣17325313+1 → t=8662657 := by decide +kernel
        exact (only c cc cd) ▸ sub cm
    · omega
  · intro q mq j power
    have mp := (mem_sdiff.mp mq).1
    have no := (mem_sdiff.mp mq).2
    have above : 10000000<q := by
      by_contra! low
      apply no
      apply toC
      refine mem_filter.mpr ⟨mp,low,?_⟩
      intro r mr
      have rp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase mr)
      have dv := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase mr)
      rw [power] at dv
      exact False.elim (ne_of_mem_erase mr ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow dv)))
    obtain ⟨lo,odd⟩ := mersenne (prime mp).1 above (res q mp (outside q mp no)) power
    refine ⟨?_,odd⟩
    by_contra! bad
    have split : j=27 ∨ j=29 := by omega
    rcases split with eq|eq
    · rw [eq] at power
      have v : q=134217727 := by norm_num at power; omega
      have dv : 7∣q := v ▸ (show 7∣134217727 by decide)
      rcases (Nat.dvd_prime (prime mp).1).mp dv with h|h <;> omega
    · rw [eq] at power
      have v : q=536870911 := by norm_num at power; omega
      have dv : 233∣q := v ▸ (show 233∣536870911 by decide)
      rcases (Nat.dvd_prime (prime mp).1).mp dv with h|h <;> omega

end FermatDeepActual7933

/- Quantitative refinement in the 7933 and 19423 family. The public
all-rank argument of @meteorite6 in #93213 gives H > 131/136000000
and at most 1977 repeated odd primes from a binary exponent at least 48.
At that same threshold the additional supplier/endpoint calculation here
gives H > 1/1000000, at most 1904 repeated odd primes, and one below
1904000000. No bound on the binary exponent follows from these estimates. -/
namespace FermatDeepBound7933
open Finset FermatSmoothLeaves FermatExterior FermatActualExterior FermatBand7933
open FermatDeepActual7933 (window)
open FermatBandCap7933 (abundance)
open FermatDeepCap7933 (boundary floor)
def threshold : ℚ := 1/1000000

theorem contradiction {n : ℕ} {S C : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (exp : 48≤n.factorization 2) (sum : (∑p∈S,invN p)≤threshold)
    (sub : C⊆ordinary n S) (lo : ∀c∈frontier C,2≤floor c)
    (edge : ∀p∈ordinary n S,p∉C → ∀c∈frontier C,c∣p+1 → floor c≤p)
    (res : ∀q∈ordinary n S\C,q%3=1)
    (mers : ∀q∈ordinary n S\C,∀j:ℕ,q+1=2^j → 31≤j ∧ j%2=1)
    (cert : abundance C*boundary C*(1/(1-8/(3*((2:ℚ)^31-2))))*(100000135/100000000)<2) : False := by
  have upper := small_excess hn two spec sub floor lo edge res (by decide : 2≤31) mers sum
    (by norm_num [threshold]) (by norm_num [threshold]) (by norm_num [threshold]) (by norm_num)
  let F := abundance C*boundary C
  let M : ℚ := 1/(1-8/(3*((2:ℚ)^31-2)))
  let U : ℚ := 1/(1-4/3*threshold/(1-threshold))
  let K : ℚ := 1/(1-threshold*threshold)
  have shape : (2:ℚ) ≤ F*((1+1/(2:ℚ)^n.factorization 2)*K*M*U) := by
    apply le_trans upper (le_of_eq ?_)
    dsimp only [F,K,M,U,abundance,boundary]
    ring
  have u0 : 0≤U := by norm_num [U,threshold]
  have m0 : 0≤M := by norm_num [M]
  have k0 : 0≤K := by norm_num [K,threshold]
  have bin : 1+(1:ℚ)/2^n.factorization 2 ≤ 1+1/2^48 := by
    apply add_le_add_right
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) exp)
  have cut : (1+(1:ℚ)/2^48)*K*M*U ≤ (1/(1-8/(3*((2:ℚ)^31-2))))*(100000135/100000000) := by norm_num [K,M,U,threshold]
  have coeff := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bin k0) m0) u0).trans cut
  have pos : 0≤F := by
    refine mul_nonneg (Finset.prod_nonneg fun q _=>by positivity) (Finset.prod_nonneg fun c mc=>?_ )
    have c2 : (2:ℚ)≤floor c := by exact_mod_cast lo c mc
    exact div_nonneg (by positivity) (by linarith)
  have result := shape.trans (mul_le_mul_of_nonneg_left coeff pos)
  change F*(1/(1-8/(3*((2:ℚ)^31-2))))*(100000135/100000000)<2 at cert
  linarith only [cert,result]

private theorem core_data (p : ℕ) (mp : p∈core) : p.Prime ∧ p≠2 ∧ p≤19423 := by
  simp only [core,mem_insert,mem_singleton] at mp
  rcases mp with h|h|h|h|h|h|h|h|h|h <;> subst p <;> norm_num

theorem short_window {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (exp : 48≤n.factorization 2)
    (known : ∀r∈core,r∣n)
    (gap : ∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core)
    (large : ∀p∈S,1000000≤p) : threshold < ∑p∈S,invN p := by
  by_contra! sum
  have base : core⊆ordinary n S := by
    intro r mr
    obtain ⟨pr,r2,lo⟩ := core_data r mr
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨r2,Nat.mem_primeFactors.mpr ⟨pr,known r mr,hn.2.ne'⟩⟩,
      fun mem=>by have := large r mem; omega⟩
  have d {p : ℕ} (mp : p∈ordinary n S) : p∣n :=
    Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp mp).1)
  have e1 {p : ℕ} (mp : p∈ordinary n S) : n.factorization p=1 := by
    have pr := (prime mp).1
    have hi := pr.factorization_pos_of_dvd hn.2.ne' (d mp)
    by_contra! bad
    exact (mem_filter.mp mp).2 ((spec p).mpr ⟨pr,(prime mp).2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have gap' (p : ℕ) (mp : p∈ordinary n S) (lo : p<49468) : p∈core :=
    gap p (prime mp).1 (prime mp).2 (d mp) (fun sq=>(mem_filter.mp mp).2 ((spec p).mpr ⟨(prime mp).1,(prime mp).2,sq⟩)) lo
  have three := base (by decide : 3∈core)
  have five := base (by decide : 5∈core)
  have res (p : ℕ) (mp : p∈ordinary n S) (hi : 49468≤p) : p%3=1 := by
    have p0 : p%3≠0 := by
      intro m
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime mp).1).mp (Nat.dvd_of_mod_eq_zero m)
      omega
    by_contra! no
    have ds : 3∣FermatOddSources.shift n p := by
      rw [FermatOddSources.shift,e1 mp,pow_one]; omega
    have df : 3∣FermatOddSources.shift n 5 := by rw [FermatOddSources.shift,e1 five,pow_one]; decide
    have same := FermatOddSources.unique hn Nat.prime_three (by decide) (e1 three)
      (mem_of_mem_erase (mem_filter.mp mp).1) (mem_of_mem_erase (mem_filter.mp five).1) ds df
    omega
  obtain ⟨sub,lo,edge,rs,ms,cert⟩ := window hn two spec large base gap' res
  exact contradiction hn two spec exp sum sub lo edge rs ms cert

theorem mass {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (exp : 48≤n.factorization 2)
    (known : ∀r∈core,r∣n)
    (gap : ∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core)
    : threshold < ∑p∈S,invN p := by
  by_cases large : ∀p∈S,1000000≤p
  · exact short_window hn two spec exp known gap large
  · push Not at large
    obtain ⟨r,mr,le⟩ := large
    have pos : (0:ℚ)<r := by exact_mod_cast ((spec r).mp mr).1.pos
    have each : (1/1000000:ℚ)< invN r := one_div_lt_one_div_of_lt pos (by exact_mod_cast le)
    have summed := Finset.single_le_sum (f:=invN) (fun p (_:p∈S)=>by dsimp [invN]; positivity) mr
    exact each.trans_le summed

theorem bounded {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (exp : 48≤n.factorization 2)
    (known : ∀r∈core,r∣n)
    (gap : ∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core)
    (size : ∀p∈S,S.card+3≤p)
    (prod : (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))))≤2101/2097) :
    (∃r∈S,r≤1903999999) ∧ S.card≤1904 := by
  have H := mass hn two spec exp known gap
  have sparse := FermatSparseCost.harmonic size prod
  have v := (lt_div_iff₀ (by positivity : (0:ℚ)<2097*((S.card:ℚ)+3))).mp (H.trans_le sparse)
  have rank : S.card≤1904 := by
    by_contra! bad
    have hw : (1905:ℚ)≤S.card := by exact_mod_cast (show 1905≤S.card by omega)
    norm_num [threshold] at v
    linarith
  refine ⟨?_,rank⟩
  by_contra! absent
  have term (p : ℕ) (mp : p∈S) : invN p≤1/1904000000 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 1904000000≤p by have := absent p mp; omega))
  have sum : (∑p∈S,invN p)≤(S.card:ℚ)/1904000000 := by
    calc _ ≤ ∑p∈S,(1/1904000000:ℚ) := sum_le_sum term
         _ = _ := by simp [div_eq_mul_inv]
  have eig := H.trans_le sum
  have bound : (S.card:ℚ)≤1904 := by exact_mod_cast rank
  unfold threshold at eig
  linarith

theorem nonseed {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (two : 2∣n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (exp : 48≤n.factorization 2)
    (known : ∀r∈core,r∣n)
    (gap : ∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core)
    (size : ∀p∈S,S.card+3≤p)
    (prod : (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-(S.card:ℚ))))≤2101/2097)
    (seed : 1903999999<z) : ∃r∈S,r≠z ∧ r.Prime ∧ r^2∣n ∧ r≤1903999999 := by
  obtain ⟨r,mr,lo⟩ := (bounded hn two spec exp known gap size prod).1
  exact ⟨r,mr,by omega,((spec r).mp mr).1,((spec r).mp mr).2.2,lo⟩

end FermatDeepBound7933

/- A smallest repeated odd prime whose exponent is odd can itself be
added to the ordinary window. Its first-power shift divides its true
shift, and every odd recipient in that shift is strictly smaller. -/
namespace FermatNearestOdd7933
open Finset FermatBand7933 FermatOddSources FermatActualExterior

private def initial (n t : ℕ) := (n.primeFactors.erase 2).filter (fun r=>r≤t)

private theorem data {n t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (mt : t∈S)
    (least : ∀r∈S,t≤r) (odd : Odd (n.factorization t)) (lo : 25000≤t)
    (known : ∀r∈core,r∣n) :
    let P := initial n t
    core⊆P ∧ t∈P ∧ (∀p∈P,p.Prime ∧ p≠2 ∧ p≤t) ∧
    (∀p∈P,p<t → n.factorization p=1) ∧
    (∀p∈P,5<p → p%3=1) ∧
    (∀p∈P,∀r∈(p+1).primeFactors.erase 2,r∈P ∧ (p+1).factorization r=1) ∧
    (∀r∈P,∀p∈P,∀q∈P,r∣p+1 → r∣q+1 → p=q) := by
  let P := initial n t
  have pf {p : ℕ} (mp : p∈P) : p∈n.primeFactors := mem_of_mem_erase (mem_filter.mp mp).1
  have pr (p : ℕ) (mp : p∈P) : p.Prime ∧ p≠2 ∧ p≤t :=
    ⟨Nat.prime_of_mem_primeFactors (pf mp),ne_of_mem_erase (mem_filter.mp mp).1,(mem_filter.mp mp).2⟩
  have below (p : ℕ) (mp : p∈P) (lt : p<t) : n.factorization p=1 := by
    have prime := (pr p mp).1
    have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors (pf mp))
    by_contra! bad
    have mem := (spec p).mpr ⟨prime,(pr p mp).2.1,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    exact (least p mem).not_gt lt
  have shift_dvd (p : ℕ) (mp : p∈P) : p+1∣shift n p := by
    by_cases eq : p=t
    · subst p
      simpa [shift,add_comm] using odd.nat_add_dvd_pow_add_pow t 1
    · have le := (pr p mp).2.2
      simp only [shift,below p mp (by omega),pow_one,add_comm,dvd_refl]
  have base : core⊆P := by
    intro p mp
    have facts : p.Prime ∧ p≠2 ∧ p≤19423 := by
      simp only [core,mem_insert,mem_singleton] at mp
      rcases mp with h|h|h|h|h|h|h|h|h|h <;> subst p <;> norm_num
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨facts.2.1,Nat.mem_primeFactors.mpr ⟨facts.1,known p mp,hn.2.ne'⟩⟩,facts.2.2.trans (by omega)⟩
  have real := (spec t).mp mt
  have tmem : t∈P := mem_filter.mpr ⟨mem_erase.mpr ⟨real.2.1,Nat.mem_primeFactors.mpr ⟨real.1,
    (dvd_pow_self t (by decide : 2≠0)).trans real.2.2,hn.2.ne'⟩⟩,le_rfl⟩
  have e3 := below 3 (base (by decide)) (by omega)
  have df : 3∣shift n 5 := (by decide : 3∣5+1).trans (shift_dvd 5 (base (by decide)))
  have res (p : ℕ) (mp : p∈P) (hi : 5<p) : p%3=1 := by
    have not0 : p%3≠0 := by
      intro m
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p mp).1).mp (Nat.dvd_of_mod_eq_zero m)
      omega
    by_contra! ne
    have dv := (show 3∣p+1 by omega).trans (shift_dvd p mp)
    have same := unique hn Nat.prime_three (by decide) e3 (pf mp) (pf (base (by decide))) dv df
    omega
  have less {p r : ℕ} (mp : p∈P) (rp : r.Prime) (r2 : r≠2) (dvd : r∣p+1) : r<p := by
    have twice := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le rp r2 (pr p mp).1 (pr p mp).2.1 dvd
    have := rp.two_le
    omega
  refine ⟨base,tmem,pr,below,res,?_,?_⟩
  · intro p mp r mr
    have rp := Nat.prime_of_mem_primeFactors (mem_of_mem_erase mr)
    have r2 := ne_of_mem_erase mr
    have dv := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase mr)
    have lt := (less mp rp r2 dv).trans_le (pr p mp).2.2
    have rs := member hn (pf mp) rp r2 (dv.trans (shift_dvd p mp))
    have mp' : r∈P := mem_filter.mpr ⟨rs,lt.le⟩
    refine ⟨mp',?_⟩
    have pos := rp.factorization_pos_of_dvd (by omega : p+1≠0) dv
    by_contra! bad
    have sq := (rp.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr (by omega : 2≤(p+1).factorization r)
    have d := (sq.trans (shift_dvd p mp)).trans (dvd_prod_of_mem (shift n) (pf mp))
    rw [total hn] at d
    have cop := ((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2
    have pow := (rp.pow_dvd_iff_le_factorization hn.2.ne').mp (cop.dvd_of_dvd_mul_left d)
    have := below r mp' lt
    omega
  · intro r mr p mp q mq dv dw
    have lt := (less mp (pr r mr).1 (pr r mr).2.1 dv).trans_le (pr p mp).2.2
    exact unique hn (pr r mr).1 (pr r mr).2.1 (below r mr lt) (pf mp) (pf mq)
      (dv.trans (shift_dvd p mp)) (dw.trans (shift_dvd q mq))

theorem optional_of_odd {n t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (mt : t∈S)
    (least : ∀r∈S,t≤r) (odd : Odd (n.factorization t)) (lo : 49468≤t) (hi : t≤10000000)
    (known : ∀r∈core,r∣n)
    (gap : ∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : t∈optional := by
  obtain ⟨base,tmem,pr,below,res,closure,unique⟩ := data hn spec mt least odd (by omega) known
  have gf (p : ℕ) (mp : p∈initial n t) (ub : p<49468) : p∈core := by
    refine gap p (pr p mp).1 (pr p mp).2.1 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp mp).1)) ?_ ub
    intro sq
    have e := below p mp (by omega)
    have := ((pr p mp).1.pow_dvd_iff_le_factorization hn.2.ne').mp sq
    omega
  have ans := cover base (fun p mp=>⟨(pr p mp).1,(pr p mp).2.1,(pr p mp).2.2.trans hi⟩)
    gf (fun p mp big=>res p mp (by omega)) closure unique tmem
  exact (mem_union.mp ans).resolve_left (fun m=>by have := (by decide : ∀p∈core,p≤19423) t m; omega)

private theorem small_window : ∀D∈front.powerset,∀j:Fin 16,
    let p := 2^j.val*(∏r∈D,r)-1
    25000≤p → p<49468 → p%3=1 → ∃d∈({5,7,17}:Finset ℕ),1<d ∧ d<p ∧ d∣p := by decide +kernel

theorem classify {n t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (mt : t∈S)
    (least : ∀r∈S,t≤r) (odd : Odd (n.factorization t)) (lo : 25000≤t) (hi : t≤10000000)
    (known : ∀r∈core,r∣n)
    (gap : ∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) : t∈optional := by
  by_cases large : 49468≤t
  · exact optional_of_odd hn spec mt least odd large hi known gap
  obtain ⟨base,tmem,pr,below,res,closure,uni⟩ := data hn spec mt least odd lo known
  let D := (t+1).primeFactors.erase 2
  let k := (t+1).factorization 2
  have incl : D⊆front := by
    intro r mr
    obtain ⟨mP,_⟩ := closure t tmem r mr
    obtain ⟨rp,r2,_⟩ := pr r mP
    have rd := Nat.dvd_of_mem_primeFactors (mem_of_mem_erase mr)
    have tp := pr t tmem
    have twice := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le rp r2 tp.1 tp.2.1 rd
    have less : r<t := by have := rp.two_le; omega
    have rr : r∈core := by
      apply gap r rp r2 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp mP).1)) _ (by omega)
      intro sq
      have e := below r mP less
      have := (rp.pow_dvd_iff_le_factorization hn.2.ne').mp sq
      omega
    have notUsed : r∉blocked := by
      intro used
      have knownParent : ∀u∈blocked,∃v∈core,u∣v+1 := by decide +kernel
      obtain ⟨v,mv,dv⟩ := knownParent r used
      have eq := uni r mP t tmem v (base mv) rd dv
      have l := (by decide : ∀u∈core,u≤19423) v mv
      omega
    exact (by decide : ∀u∈core,u∉blocked → u∈front) r rr notUsed
  have tp := pr t tmem
  have m2 : 2∈(t+1).primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,(tp.1.odd_of_ne_two tp.2.1).add_one.two_dvd,by omega⟩
  have fac : t+1=2^k*(∏r∈D,r) := by
    calc t+1=∏r∈(t+1).primeFactors,r^(t+1).factorization r := Nat.prod_primeFactors_pow_factorization (by omega)
         _=2^k*∏r∈D,r^(t+1).factorization r := (Finset.mul_prod_erase _ _ m2).symm
         _=_ := by congr 1; exact prod_congr rfl (fun r mr=>by rw [(closure t tmem r mr).2,pow_one])
  have klt : k<16 := by
    by_contra! no
    have pow := Nat.pow_le_pow_right (by decide : 0<2) no
    have cap := Nat.le_of_dvd (by omega : 0<t+1) (Nat.ordProj_dvd (t+1) 2)
    change 2^k≤t+1 at cap
    norm_num at pow
    omega
  have check := small_window D (mem_powerset.mpr incl) ⟨k,klt⟩
  change 25000≤2^k*(∏r∈D,r)-1 → 2^k*(∏r∈D,r)-1<49468 → (2^k*(∏r∈D,r)-1)%3=1 →
    ∃d∈({5,7,17}:Finset ℕ),1<d ∧ d<2^k*(∏r∈D,r)-1 ∧ d∣2^k*(∏r∈D,r)-1 at check
  rw [←fac,Nat.add_sub_cancel] at check
  obtain ⟨d,_,dl,dh,dv⟩ := check lo (by omega) (res t tmem (by omega))
  rcases (Nat.dvd_prime tp.1).mp dv with h|h <;> omega

theorem four_below_million {n t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (spec : ∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (mt : t∈S)
    (least : ∀r∈S,t≤r) (odd : Odd (n.factorization t)) (lo : 25000≤t) (hi : t<1000000)
    (known : ∀r∈core,r∣n)
    (gap : ∀p:ℕ,p.Prime → p≠2 → p∣n → ¬p^2∣n → p<49468 → p∈core) :
    t∈({63463,131071,155383,524287}:Finset ℕ) ∧ t%12=7 := by
  have m := classify hn spec mt least odd lo (by omega) known gap
  exact (by decide : ∀p∈optional,p<1000000 →
    p∈({63463,131071,155383,524287}:Finset ℕ) ∧ p%12=7) t m hi

end FermatNearestOdd7933
