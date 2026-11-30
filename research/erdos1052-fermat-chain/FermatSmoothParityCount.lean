import FermatSmoothExponentCount

/-! Except for 3 itself, a prime smooth successor forces opposite
parities for its dyadic exponent and its exponent at 65537. -/
namespace FermatSmoothParityCount
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatFixed8039Phase FermatWindowRankByPrefix
open FermatSmoothWindowRank (triple)
open FermatActualExterior FermatOddSources

def slices (L J K:ℕ) := (range J ×ˢ range K).sigma fun t=>range ((L-16*t.1-20*t.2+1)/2)
def value (v:Σ _t:(ℕ×ℕ),ℕ):ℕ:=triple (2*v.2+(1-v.1.1%2),v.1.1,v.1.2)
def choices (L J K:ℕ):Finset ℕ:=insert 3 ((slices L J K).image value)
def count (L J K:ℕ):ℕ:=1+∑j∈range J,∑k∈range K,((L-16*j-20*k+1)/2)

theorem size (L J K:ℕ):(choices L J K).card≤count L J K:=by
  have inner:=card_image_le (s:=slices L J K) (f:=value)
  have ins:=card_insert_le (α:=ℕ) 3 ((slices L J K).image value)
  unfold count choices
  have b:(image value (slices L J K)).card≤∑j∈range J,∑k∈range K,((L-16*j-20*k+1)/2):=by
    simpa [slices,card_sigma,sum_product] using inner
  omega

theorem parity {p i j k:ℕ} (pr:p.Prime) (eq:p+1=2^i*65537^j*y^k) : p=3 ∨ i%2=1-j%2:=by
  by_cases ev:(i+j)%2=0
  · have z:65537^j ≡ 2^j [MOD 3]:=(show 65537≡2 [MOD 3] by decide).pow j
    have yz:y^k ≡ 1 [MOD 3]:=by simpa only [one_pow] using (show y≡1 [MOD 3] by decide).pow k
    have r:p+1≡2^(i+j) [MOD 3]:=by
      rw [eq,pow_add]
      simpa only [mul_one] using (z.mul_left (2^i)).mul yz
    have half:i+j=2*((i+j)/2):=by omega
    have base:2^(i+j)≡1 [MOD 3]:=by
      rw [half,pow_mul]
      simpa only [one_pow] using (show 2^2≡1 [MOD 3] by decide).pow ((i+j)/2)
    have f:=r.trans base
    change (p+1)%3=1%3 at f
    have div:3∣p:=by omega
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp div).symm
  · exact Or.inr (by omega)

theorem shrink {p L J K:ℕ} (pr:p.Prime) (sm:p∈FermatSmoothExponentCount.choices L J K) :
    p∈choices L J K:=by
  obtain ⟨⟨⟨j,k⟩,i⟩,mv,eq⟩:=mem_image.mp sm
  have v:=mem_sigma.mp mv
  have jk:(j,k)∈range J ×ˢ range K:=v.1
  have lt:i<L-16*j-20*k:=mem_range.mp v.2
  change 2^i*65537^j*y^k-1=p at eq
  have pos:0<2^i*65537^j*y^k:=Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (pow_pos (by decide) _)) (pow_pos (by decide) _)
  rcases parity pr (show p+1=2^i*65537^j*y^k by omega) with e|u
  · exact mem_insert.mpr (Or.inl e)
  · apply mem_insert_of_mem
    apply mem_image.mpr
    refine ⟨⟨(j,k),i/2⟩,?_,?_⟩
    · apply mem_sigma.mpr
      exact ⟨jk,mem_range.mpr (show i/2<(L-16*j-20*k+1)/2 by omega)⟩
    · change 2^(2*(i/2)+(1-j%2))*65537^j*y^k-1=p
      rwa [show 2*(i/2)+(1-j%2)=i by omega]

theorem threshold {n m W L J K H T C:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (wide:19423≤W) (b2:W+1<2^L) (bz:W+1<65537^J) (by0:W+1<y^K)
    (sz:count L J K ≤ H) (scale:2*(T+2)≤2^C) (room:(L*H+C)*2^(T+1)<198529729136):
    T≤(far n y W).card:=by
  have a:198529729136≤n.factorization 2:=by by_contra! t; exact bad (FermatLastBinaryPeriod.squarefree_below h t)
  apply reduced h wide _ scale (room.trans_le a)
  apply FermatPureWindowDenominator.from_children h (by omega) ((size L J K).trans sz) (by omega : W≤2^L)
  intro p hp missing
  obtain ⟨pm,cap⟩:=mem_filter.mp hp
  rcases FermatSmoothWindowRank.grid_or_child h pm cap b2 bz by0 with small|⟨q,qm,lt,hit⟩
  · exact False.elim (missing (shrink (prime pm).1 (FermatSmoothExponentCount.shrink small cap b2)))
  · exact ⟨q,mem_filter.mpr ⟨qm,lt.trans cap⟩,hit⟩
end FermatSmoothParityCount
#print axioms FermatSmoothParityCount.threshold
