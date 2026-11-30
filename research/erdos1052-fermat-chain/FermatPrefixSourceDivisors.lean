import FermatDistantDyadicMass
import FermatFixed8039Incoming

/-! An ordinary prime supplied by an exceptional component cannot cancel
from the denominator of an ordinary prefix containing that prime. -/
namespace FermatPrefixSourceDivisors
open Finset FermatK4MultiplierWindow FermatK4CutoffPrimes FermatBinaryPartition
open FermatWindowRankByPrefix FermatAdaptiveSeparation
open FermatFixed8039Phase (y)
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatOddSources

theorem source_product {n u m s N d:ℕ} {F T:Finset ℕ} (h:Branch n u m)
    (ordinaryF:F⊆ordinary n {65537,u}) (sm:s∈n.primeFactors) (off:s∉F) (included:T⊆F)
    (root:∀p∈T,p∣shift n s) (dp:0<d) (eq:(∏p∈F,unit p)=ratio N d):
    (∏p∈T,p)∣d:=by
  have pos:∀p∈F,0<p:=fun _ hp=>(prime (ordinaryF hp)).1.pos
  have op:0<∏p∈F,p:=prod_pos pos
  have frac:(∏p∈F,unit p)=((∏p∈F,(p+1):ℕ):ℚ)/((∏p∈F,p:ℕ):ℚ):=by
    push_cast
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p mp
    have pn:(p:ℚ)≠0:=by exact_mod_cast (pos p mp).ne'
    simp only [unit]; field_simp
  have cross:(∏p∈F,(p+1))*d=N*(∏p∈F,p):=by
    rw [frac,ratio] at eq
    exact_mod_cast ((div_eq_div_iff (by exact_mod_cast op.ne') (by exact_mod_cast dp.ne')).mp eq)
  have val {p:ℕ} (pm:p∈F): n.factorization p=1:=by
    obtain ⟨mp,excluded⟩:=mem_filter.mp (ordinaryF pm)
    exact simple h (mem_of_mem_erase mp) (ne_of_mem_erase mp)
      (fun e=>excluded (by simp [e])) (fun e=>excluded (by simp [e]))
  apply Finset.prod_primes_dvd d (fun p hp=>(prime (ordinaryF (included hp))).1.prime)
  intro p hp
  obtain ⟨pr,nt⟩:=prime (ordinaryF (included hp))
  have rd:p∣∏q∈F,q:=dvd_prod_of_mem id (included hp)
  have fact:p∣(∏q∈F,(q+1))*d:=cross ▸ dvd_mul_of_dvd_right rd N
  rcases pr.dvd_mul.mp fact with other|good
  · obtain ⟨q,qm,edge⟩:=(Prime.dvd_finsetProd_iff pr.prime (fun q:ℕ=>q+1)).mp other
    have same:=unique h.perfect pr nt (val (included hp)) sm (mem_of_mem_erase (mem_filter.mp (ordinaryF qm)).1)
      (root p hp) (by simpa only [shift,val qm,pow_one,Nat.add_comm 1] using edge)
    exact False.elim (off (same ▸ qm))
  · exact good

theorem fraction {n m W L J K H:ℕ} (h:Branch n y m) (wp:0<W)
    (b2:W+1<2^L) (bz:W+1<65537^J) (bp:W+1<y^K) (size:FermatSmoothParityCount.count L J K≤H):
    ∃N d:ℕ,0<d ∧ d≤2^(L*H) ∧ (∏p∈smallPrimes n y W,unit p)=ratio N d:=by
  apply FermatPureWindowDenominator.from_children h wp ((FermatSmoothParityCount.size L J K).trans size) (by omega : W≤2^L)
  intro p hp missing
  obtain ⟨pm,cap⟩:=mem_filter.mp hp
  rcases FermatSmoothWindowRank.grid_or_child h pm cap b2 bz bp with small|⟨q,qm,lt,hit⟩
  · exact False.elim (missing (FermatSmoothParityCount.shrink (prime pm).1 (FermatSmoothExponentCount.shrink small cap b2)))
  · exact ⟨q,mem_filter.mpr ⟨qm,lt.trans cap⟩,hit⟩

theorem binary {n m W D:ℕ} (h:Branch n y m) (cap:∀p∈roots n y,p≤W)
    (frac:∃N d:ℕ,0<d ∧ d≤2^D ∧ (∏p∈smallPrimes n y W,unit p)=ratio N d):
    (∏p∈roots n y,p)≤2^D:=by
  obtain ⟨N,d,dp,bound,eq⟩:=frac
  have inc:roots n y⊆smallPrimes n y W:=fun p hp=>mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hp).1).1,cap p hp⟩
  have off:2∉smallPrimes n y W:=fun hp=>(prime (mem_filter.mp hp).1).2 rfl
  have dvd:=source_product h (filter_subset (·≤W) (ordinary n {65537,y})) (FermatK4CutoffPrimes.binary h) off inc
    (fun p hp=>by simpa only [shift,seed,Nat.add_comm 1] using (mem_filter.mp hp).2) dp eq
  exact (Nat.le_of_dvd dp dvd).trans bound
end FermatPrefixSourceDivisors
#print axioms FermatPrefixSourceDivisors.source_product
#print axioms FermatPrefixSourceDivisors.fraction
#print axioms FermatPrefixSourceDivisors.binary
