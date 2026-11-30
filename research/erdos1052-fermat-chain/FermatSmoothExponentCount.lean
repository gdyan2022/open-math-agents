import FermatSmoothWindowRank

/-! The three smooth exponents occupy a simplex, since the odd bases
exceed 2^16 and 2^20. Bounding its size sharpens the distant cutoffs. -/
namespace FermatSmoothExponentCount
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatFixed8039Phase FermatWindowRankByPrefix
open FermatSmoothWindowRank (triple)

def slices (L J K:ℕ) :=
  (range J ×ˢ range K).sigma fun t=>range (L-16*t.1-20*t.2)
def value (v:Σ _t:(ℕ×ℕ),ℕ):ℕ:=triple (v.2,v.1.1,v.1.2)
def choices (L J K:ℕ):Finset ℕ := (slices L J K).image value
def count (L J K:ℕ):ℕ:=∑j∈range J,∑k∈range K,(L-16*j-20*k)

theorem size (L J K:ℕ):(choices L J K).card≤count L J K:=by
  have b:=card_image_le (s:=slices L J K) (f:=value)
  simpa [choices,slices,count,card_sigma,sum_product] using b

theorem shrink {p W L J K:ℕ} (sm:p∈FermatSmoothWindowRank.grid L J K) (wp:p≤W) (bits:W+1<2^L) :
    p∈choices L J K:=by
  obtain ⟨⟨i,j,k⟩,mv,eq⟩:=mem_image.mp sm
  obtain ⟨_,jk⟩:=mem_product.mp mv
  have pos:0<2^i*65537^j*y^k:=Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (pow_pos (by decide) _)) (pow_pos (by decide) _)
  change 2^i*65537^j*y^k-1=p at eq
  have term:2^i*65537^j*y^k=p+1:=by omega
  have lower:2^(i+16*j+20*k)≤2^i*65537^j*y^k:=by
    rw [pow_add,pow_add,pow_mul,pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)) (Nat.pow_le_pow_left (by decide) k)
  have lt:i+16*j+20*k<L:=(Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (lower.trans_lt (term ▸ (by omega)))
  apply mem_image.mpr
  refine ⟨⟨(j,k),i⟩,?_,eq⟩
  apply mem_sigma.mpr
  exact ⟨jk,mem_range.mpr (show i<L-16*j-20*k by omega)⟩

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
  · exact False.elim (missing (shrink small cap b2))
  · exact ⟨q,mem_filter.mpr ⟨qm,lt.trans cap⟩,hit⟩
end FermatSmoothExponentCount
#print axioms FermatSmoothExponentCount.threshold
