import FermatPureWindowDenominator
import FermatWindowRankByPrefix

/-! For any cutoff, the only ordinary primes that need be left over in
a cancellation matching have successors of the form 2^i z^j y^k. -/
namespace FermatSmoothWindowRank
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition FermatFixed8039Phase
open FermatActualExterior FermatOddSources FermatBand7933 FermatWindowRankByPrefix

def triple (v : ℕ×ℕ×ℕ):ℕ:=2^v.1*65537^v.2.1*y^v.2.2-1
def grid (I J K:ℕ):Finset ℕ:=(range I ×ˢ (range J ×ˢ range K)).image triple

theorem grid_card (I J K:ℕ):(grid I J K).card≤I*J*K:=by
  simpa [grid,card_product,Nat.mul_assoc] using (card_image_le (f:=triple) (s:=range I ×ˢ (range J ×ˢ range K)))

private theorem supported {p:ℕ} (h:(p+1).primeFactors⊆({2,65537,y}:Finset ℕ)) :
    p+1=2^(p+1).factorization 2*65537^(p+1).factorization 65537*y^(p+1).factorization y:=by
  let f (r:ℕ):=r^(p+1).factorization r
  have ext:(∏r∈(p+1).primeFactors,f r)=∏r∈({2,65537,y}:Finset ℕ),f r:=by
    apply prod_subset h
    intro r _ off
    have zero:(p+1).factorization r=0:=by
      by_cases rp:r.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd (fun dv=>off (Nat.mem_primeFactors.mpr ⟨rp,dv,(Nat.succ_pos p).ne'⟩))
      · exact Nat.factorization_eq_zero_of_not_prime _ rp
    simp [f,zero]
  have eq:=Nat.prod_primeFactors_pow_factorization (Nat.succ_pos p).ne'
  change p+1=∏r∈(p+1).primeFactors,f r at eq
  rw [ext] at eq
  simpa [f,prod_insert,FermatFixed8039Phase.y,Nat.mul_assoc] using eq

theorem grid_or_child {n m W I J K p:ℕ} (h:Branch n y m) (pm:p∈ordinary n {65537,y})
    (lim:p≤W) (b2:W+1<2^I) (bz:W+1<65537^J) (by0:W+1<y^K) :
    p∈grid I J K ∨ ∃q∈ordinary n {65537,y},q≤p ∧ q∣p+1:=by
  by_cases entirely:(p+1).primeFactors ⊆ ({2,65537,y}:Finset ℕ)
  · have less {q T:ℕ} (qp:0<q) (test:W+1<q^T): (p+1).factorization q < T:=by
      by_contra! ge
      have dvd:=Nat.ordProj_dvd (p+1) q
      have lower:=Nat.le_of_dvd (Nat.succ_pos p) dvd
      have wq:=Nat.pow_le_pow_right qp ge
      change q^(p+1).factorization q≤p+1 at lower
      omega
    refine Or.inl (mem_image.mpr ⟨((p+1).factorization 2,(p+1).factorization 65537,(p+1).factorization y),?_,?_⟩)
    · exact mem_product.mpr ⟨mem_range.mpr (less (by decide) b2),mem_product.mpr ⟨mem_range.mpr (less (by decide) bz),mem_range.mpr (less (by decide) by0)⟩⟩
    · change 2^(p+1).factorization 2*65537^(p+1).factorization 65537*y^(p+1).factorization y-1=p
      have:=supported entirely
      omega
  · obtain ⟨q,mq,out⟩:=Finset.not_subset.mp entirely
    have pr:=Nat.prime_of_mem_primeFactors mq
    have dv:=Nat.dvd_of_mem_primeFactors mq
    simp only [mem_insert,mem_singleton,not_or] at out
    have pn:=mem_of_mem_erase (mem_filter.mp pm).1
    have one:=simple h pn (ne_of_mem_erase (mem_filter.mp pm).1)
      (fun eq=>(mem_filter.mp pm).2 (by simp [eq])) (fun eq=>(mem_filter.mp pm).2 (by simp [eq]))
    have form:shift n p=p+1:=by simp [shift,one,Nat.add_comm]
    have born:=member h.perfect pn pr out.1 (form ▸ dv)
    have ord:q∈ordinary n {65537,y}:=mem_filter.mpr ⟨born,by simp [out.2.1,out.2.2]⟩
    have le:=Nat.le_of_dvd (Nat.succ_pos p) dv
    obtain ⟨u,up⟩:=(prime pm).1.odd_of_ne_two (prime pm).2
    obtain ⟨v,vq⟩:=pr.odd_of_ne_two out.1
    exact Or.inr ⟨q,ord,by omega,dv⟩

theorem threshold {n m W I J K L T C:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n))
    (wide:19423≤W) (bits:W≤2^L) (b2:W+1<2^I) (bz:W+1<65537^J) (by0:W+1<y^K)
    (scale:2*(T+2)≤2^C) (room:(L*(I*J*K)+C)*2^(T+1)<198529729136):
    T≤(far n y W).card:=by
  have a:198529729136≤n.factorization 2:=by by_contra! t; exact bad (FermatLastBinaryPeriod.squarefree_below h t)
  apply reduced h wide _ scale (room.trans_le a)
  apply FermatPureWindowDenominator.from_children h (by omega) (grid_card I J K) bits
  intro p hp missing
  obtain ⟨pm,cap⟩:=mem_filter.mp hp
  obtain ⟨q,qm,lt,hit⟩:=(grid_or_child h pm cap b2 bz by0).resolve_left missing
  exact ⟨q,mem_filter.mpr ⟨qm,lt.trans cap⟩,hit⟩
end FermatSmoothWindowRank
#print axioms FermatSmoothWindowRank.grid_or_child
#print axioms FermatSmoothWindowRank.threshold
