import FermatVariableOrdinaryMass

/-! Once the least new ordinary prime has been chosen, every strictly
smaller ordinary prime was already present in the preceding prefix. -/
namespace FermatVariablePrefixClip
open Finset FermatK4MultiplierWindow FermatBinaryPartition FermatNextOrdinaryState
open EarlierPairArithmetic.FermatActualExterior
open FermatAdaptiveSeparation (unit ratio)
open FermatFixed8039Phase (y)

theorem clipped {n m last p K J R N d A V:ℕ} {xs:List ℕ}
    (h:Branch n y m) (bad:¬Squarefree (seed n)) (M:ℕ) (high:M≤n.factorization 2) (few:(ordinary n {65537,y}).card≤J)
    (old:State n xs last) (extended:State n (p::xs) p) (pos:0<K) (cap:K≤2^128)
    (count:J+3≤R+(knownSet xs).card) (den:0<d)
    (num:(∏r∈knownSet xs,unit r)=ratio N d) (raw:(∏r∈knownSet xs,r)≤V)
    (limit:A+38+J≤2*M) (us:List ℕ)
    (check:FermatErasedProductBound.check A K R d V (ratio N d) us=true) : p<K := by
  by_contra! ge
  have saved : State n xs (K-1):=by
    refine ⟨old.legal,?_⟩
    intro r rm cut
    have small:r<p:=by omega
    exact (List.mem_cons.mp (extended.covered r rm small.le)).resolve_left (by omega)
  exact FermatVariableOrdinaryMass.finish h bad M high few saved pos (Or.inl ⟨by omega,cap⟩)
    count den num raw limit us check

end FermatVariablePrefixClip
#print axioms FermatVariablePrefixClip.clipped
