import BinaryOrdinaryPoolStructure

/-! The next ordinary prime can only use simple odd factors that have not
already divided the shift of a member of the known prefix.  This cuts
down the list in the bounded subset-product enumeration. -/
namespace FermatNextOrdinaryShape
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatK4CutoffPrimes
open FermatActualExterior FermatBand7933
open FermatOrdinaryPool (products)

theorem restrict {cap : ℕ} (keep : ℕ → Bool) (L : List ℕ) {d : ℕ}
    (hit : d ∈ products cap L) (valid : ∀ p ∈ L, p ∣ d → keep p = true) :
    d ∈ products cap (L.filter keep) := by
  induction L generalizing d with
  | nil => exact hit
  | cons p tail ih =>
    let rest := products cap tail
    change d ∈ rest ++ ((rest.map (p * ·)).filter (· ≤ cap)) at hit
    have carry {u : ℕ} (mem : u ∈ rest) (dv : u ∣ d) : u ∈ products cap (tail.filter keep) :=
      ih mem (fun r hr hru => valid r (List.mem_cons_of_mem _ hr) (hru.trans dv))
    rcases List.mem_append.mp hit with old | added
    · have ok := carry old (dvd_refl d)
      by_cases yes : keep p = true
      · rw [List.filter_cons_of_pos yes]
        exact List.mem_append_left _ ok
      · simpa only [List.filter_cons_of_neg yes] using ok
    · obtain ⟨mapped,lb⟩ := List.mem_filter.mp added
      obtain ⟨u,um,eq⟩ := List.mem_map.mp mapped
      have yes := valid p (by simp) (eq ▸ dvd_mul_right p u)
      rw [List.filter_cons_of_pos yes]
      apply List.mem_append_right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr
        ⟨u,carry um (eq ▸ dvd_mul_left u p),eq⟩,lb⟩

def unspent (known : List ℕ) (r : ℕ) : Bool :=
  known.all fun p => decide (¬r ∣ p+1)

theorem shape {n y m q u : ℕ} (h : Branch n y m) (ne : y≠65537)
    (oq : q ∈ outside n y) (upper : q ≤ u) (F L : List ℕ)
    (ordinaryF : ∀ p ∈ F, p ∈ ordinary n {65537,y})
    (fresh : q ∉ F) (knownL : ∀ r ∈ L, r ∈ F)
    (prior : ∀ r : ℕ, r<q → r∈ordinary n {65537,y} → r∉core → r∈L) :
    ∃ i a b d : ℕ, 0 < i ∧ q+1=2^i*65537^a*y^b*d ∧
      d ∈ products ((u+1)/2) (([223,7933,19423]++L).filter (unspent F)) := by
  obtain ⟨qo,qcore⟩ := mem_sdiff.mp oq
  obtain ⟨i,a,b,d,pos,form,hit⟩ :=
    FermatOrdinaryPool.decomposition h ne qo qcore upper L prior
  refine ⟨i,a,b,d,pos,form,restrict _ _ hit ?_⟩
  intro r hr dv
  have ro : r ∈ ordinary n {65537,y} := by
    rcases List.mem_append.mp hr with coreR | extR
    · apply base h
      have slots : ∀ s ∈ ([223,7933,19423]:List ℕ), s ∈ core := by decide +kernel
      exact slots r coreR
    · exact ordinaryF r (knownL r extR)
  have primeMem {s : ℕ} (os : s ∈ ordinary n {65537,y}) : s ∈ n.primeFactors :=
    mem_of_mem_erase (mem_filter.mp os).1
  have val {s : ℕ} (os : s ∈ ordinary n {65537,y}) : n.factorization s=1 :=
    simple h (primeMem os) (prime os).2 (fun e => (mem_filter.mp os).2 (by simp [e]))
      (fun e => (mem_filter.mp os).2 (by simp [e]))
  have source : r ∣ q+1 := form ▸ dvd_mul_of_dvd_right dv _
  apply List.all_eq_true.mpr
  intro p pm
  apply decide_eq_true
  intro ed
  have po := ordinaryF p pm
  have eq := FermatOddSources.unique h.perfect (prime ro).1 (prime ro).2 (val ro) (primeMem qo)
    (primeMem po) (by simpa only [FermatOddSources.shift,val qo,pow_one,add_comm (1:ℕ)] using source)
    (by simpa only [FermatOddSources.shift,val po,pow_one,add_comm (1:ℕ)] using ed)
  exact fresh (eq ▸ pm)

end FermatNextOrdinaryShape
#print axioms FermatNextOrdinaryShape.restrict
#print axioms FermatNextOrdinaryShape.shape
