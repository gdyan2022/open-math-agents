import FermatPrefixSourceDivisors

/-! Of six parity-admissible smooth exponents in each adjacent pair of
partner exponents and block of three dyadic exponents, exactly one gives
a multiple of seven. -/
namespace FermatSmoothSevenGrid
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatFixed8039Phase FermatWindowRankByPrefix
open FermatAdaptiveSeparation FermatActualExterior

def offsets (j b:ℕ):Finset (ℕ×ℕ):=(range 2 ×ˢ range 3).filter (fun r =>
    (4*r.2+2*(1-j%2)+j+2*b+r.1)%6≠0)
private theorem five_finite:∀j:Fin 6,∀b:Fin 3,(offsets j b).card=5:=by decide +kernel
def height (L j b:ℕ):ℕ:=(((L+1)/2-8*j-20*b)+2)/3
def cells (L J K:ℕ):= (range J ×ˢ range ((K+1)/2)).sigma (fun h=>range (height L h.1 h.2))
def points (L J K:ℕ):=(cells L J K).sigma (fun c=>offsets (c.1.1%6) (c.1.2%3))
def number (v:Σ _c:(Σ _h:(ℕ×ℕ),ℕ),ℕ×ℕ):ℕ:=
  let j:=v.1.1.1
  let k:=2*v.1.1.2+v.2.1
  let t:=3*v.1.2+v.2.2
  2^(2*t+(1-j%2))*65537^j*y^k-1
def choices (L J K:ℕ):Finset ℕ:=insert 3 (insert 7 ((points L J K).image number))
def count (L J K:ℕ):ℕ:=2+5*∑j∈range J,∑b∈range ((K+1)/2),height L j b

theorem size (L J K:ℕ):(choices L J K).card≤count L J K:=by
  have sz:(points L J K).card=(cells L J K).card*5:=by
    rw [points,card_sigma]
    have eq (c:Σ _h:(ℕ×ℕ),ℕ):(offsets (c.1.1%6) (c.1.2%3)).card=5:=
      five_finite ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩
    simp [eq]
  have sc:(cells L J K).card=∑j∈range J,∑b∈range ((K+1)/2),height L j b:=by
    simp [cells,card_sigma,sum_product]
  have img:=card_image_le (s:=points L J K) (f:=number)
  have ins:=card_insert_le (α:=ℕ) 7 ((points L J K).image number)
  have ext:=card_insert_le (α:=ℕ) 3 (insert 7 ((points L J K).image number))
  unfold choices count
  omega

private theorem excluded {p i j k:ℕ} (pr:p.Prime) (form:p+1=2^i*65537^j*y^k)
    (off:(2*i+j+k)%6=0):p=7:=by
  have a:2 ≡ 3^2 [MOD 7]:=by decide
  have z:65537 ≡ 3 [MOD 7]:=by decide
  have v:y ≡ 3 [MOD 7]:=by decide
  have mod:p+1 ≡ 3^(2*i+j+k) [MOD 7]:=by
    rw [form,pow_add,pow_add,pow_mul]
    exact ((a.pow i).mul (z.pow j)).mul (v.pow k)
  have div:2*i+j+k=6*((2*i+j+k)/6):=by omega
  have one:3^(2*i+j+k) ≡ 1 [MOD 7]:=by
    conv_lhs => rw [div,pow_mul]
    simpa only [one_pow] using (by decide : 3^6 ≡ 1 [MOD 7]).pow ((2*i+j+k)/6)
  have hit:=mod.trans one
  change (p+1)%7=1%7 at hit
  exact ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) pr).mp (by omega)).symm

theorem shrink {p L J K:ℕ} (pr:p.Prime) (old:p∈FermatSmoothParityCount.choices L J K):p∈choices L J K:=by
  rcases mem_insert.mp old with eq|other
  · exact mem_insert.mpr (Or.inl eq)
  obtain ⟨⟨⟨j,k⟩,t⟩,mem,eq⟩:=mem_image.mp other
  obtain ⟨jk,rt⟩:=mem_sigma.mp mem
  have jp:j<J:=mem_range.mp (mem_product.mp jk).1
  have kp:k<K:=mem_range.mp (mem_product.mp jk).2
  have ht:t<(L-16*j-20*k+1)/2:=mem_range.mp rt
  change 2^(2*t+(1-j%2))*65537^j*y^k-1=p at eq
  by_cases seven:p=7
  · exact mem_insert_of_mem (mem_insert.mpr (Or.inl seven))
  have pos:0<2^(2*t+(1-j%2))*65537^j*y^k:=Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (pow_pos (by decide) _)) (pow_pos (by decide) _)
  have ok:(2*(2*t+(1-j%2))+j+k)%6≠0:=fun no=>seven (excluded pr (show p+1=_ by omega) no)
  apply mem_insert_of_mem
  apply mem_insert_of_mem
  apply mem_image.mpr
  refine ⟨⟨⟨(j,k/2),t/3⟩,(k%2,t%3)⟩,?_,?_⟩
  · apply mem_sigma.mpr
    constructor
    · apply mem_sigma.mpr
      constructor
      · exact mem_product.mpr ⟨mem_range.mpr jp,mem_range.mpr (show k/2<(K+1)/2 by omega)⟩
      · apply mem_range.mpr
        change t/3 < (((L+1)/2-8*j-20*(k/2))+2)/3
        omega
    · apply mem_filter.mpr
      refine ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),mem_range.mpr (Nat.mod_lt _ (by decide))⟩,?_⟩
      change (4*(t%3)+2*(1-j%6%2)+j%6+2*((k/2)%3)+k%2)%6≠0
      omega
  · change 2^(2*(3*(t/3)+t%3)+(1-j%2))*65537^j*y^(2*(k/2)+k%2)-1=p
    rwa [show 3*(t/3)+t%3=t by omega,show 2*(k/2)+k%2=k by omega]

theorem fraction {n m W L J K H:ℕ} (h:Branch n y m) (wp:0<W)
    (b2:W+1<2^L) (bz:W+1<65537^J) (bp:W+1<y^K) (size0:count L J K≤H):
    ∃N d:ℕ,0<d ∧ d≤2^(L*H) ∧ (∏p∈smallPrimes n y W,unit p)=ratio N d:=by
  apply FermatPureWindowDenominator.from_children h wp ((size L J K).trans size0) (by omega : W≤2^L)
  intro p hp missing
  obtain ⟨pm,cap⟩:=mem_filter.mp hp
  rcases FermatSmoothWindowRank.grid_or_child h pm cap b2 bz bp with small|⟨q,qm,lt,hit⟩
  · have parity:=FermatSmoothParityCount.shrink (prime pm).1 (FermatSmoothExponentCount.shrink small cap b2)
    exact False.elim (missing (shrink (prime pm).1 parity))
  · exact ⟨q,mem_filter.mpr ⟨qm,lt.trans cap⟩,hit⟩

end FermatSmoothSevenGrid
#print axioms FermatSmoothSevenGrid.size
#print axioms FermatSmoothSevenGrid.shrink
#print axioms FermatSmoothSevenGrid.fraction
