import FermatWindowDenominator
import BinarySource8039Suppliers

/-! Through the wide cutoff, only 26 ordinary labels can have a successor
with no ordinary odd factor, including three in the core. -/
namespace FermatPureWindowDenominator
open Finset FermatAdaptiveSeparation FermatK4MultiplierWindow FermatBinaryPartition FermatOddSources
open FermatK4CutoffPrimes FermatActualExterior FermatBand7933 FermatFixed8039Phase
open FermatSource8039Window (w)

def pure : Finset ℕ := {3,7,31,131071,524287,2147483647,262147,1073758207,4295032831,17180131327,
  4398113619967,70369817919487,4503668346847231,288234774198222847,34360786951,9007474134745087,
  144119586155921407,4503805788946447,3086977,12347911,197566591,4764716586241,
  1219767446077951,19516279137247231,26517343723323391,848567947068088447}

def witness (p:ℕ):ℕ:=(p+1)/Nat.gcd (p+1) ((2*65537*1543489)^60)
def checked (p:ℕ):Prop:=p∉pure → 1<witness p ∧ witness p∣p+1 ∧
  ¬2∣witness p ∧ ¬65537∣witness p ∧ ¬1543489∣witness p
instance (p:ℕ):Decidable (checked p):=by unfold checked; infer_instance
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem data: (∀p∈core,checked p) ∧ (∀p∈w.pool,checked p):=by decide +kernel

private theorem ordinaryChild {n m p:ℕ} (h:Branch n y m) (pm:p∈ordinary n {65537,y}) (c:checked p)
    (notPure:p∉pure): ∃q∈ordinary n {65537,y},q≤p ∧ q∣p+1:=by
  let d:=witness p
  let q:=d.minFac
  obtain ⟨large,div,off2,offz,offy⟩:=c notPure
  have pr:q.Prime:=Nat.minFac_prime (by omega : witness p≠1)
  have qd:q∣d:=Nat.minFac_dvd d
  have hit:q∣p+1:=qd.trans div
  have two:q≠2:=fun eq=>off2 (eq ▸ qd)
  have nz:q≠65537:=fun eq=>offz (eq ▸ qd)
  have ny:q≠y:=by intro eq; apply offy; change y∣d; rwa [←eq]
  have pn:=mem_of_mem_erase (mem_filter.mp pm).1
  have one:=simple h pn (ne_of_mem_erase (mem_filter.mp pm).1)
    (fun eq=>(mem_filter.mp pm).2 (by simp [eq])) (fun eq=>(mem_filter.mp pm).2 (by simp [eq]))
  have value:shift n p=p+1:=by simp [shift,one,Nat.add_comm]
  have belongs:=member h.perfect pn pr two (value ▸ hit)
  have ordinaryQ:q∈ordinary n {65537,y}:=mem_filter.mpr ⟨belongs,by simp [nz,ny]⟩
  have maxq:=Nat.le_of_dvd (Nat.succ_pos p) hit
  have oddP:Odd p:=(prime pm).1.odd_of_ne_two (prime pm).2
  have oddQ:=pr.odd_of_ne_two two
  obtain ⟨a,pa⟩:=oddP
  obtain ⟨b,qb⟩:=oddQ
  exact ⟨q,ordinaryQ,by omega,hit⟩

theorem from_children {n m W K L:ℕ} {U:Finset ℕ} (h:Branch n y m) (wp:0<W) (size:U.card≤K) (bits:W≤2^L)
    (choose:∀p∈(ordinary n {65537,y}).filter (·≤W),p∉U → ∃q∈(ordinary n {65537,y}).filter (·≤W),q∣p+1):
    let F:=(ordinary n {65537,y}).filter (·≤W)
    ∃N d:ℕ,0<d ∧ d≤2^(L*K) ∧ (∏p∈F,unit p)=ratio N d:=by
  classical
  let F:=(ordinary n {65537,y}).filter (·≤W)
  have supp {p:ℕ} (hp:p∈F):p∈ordinary n {65537,y}:=(mem_filter.mp hp).1
  have width {p:ℕ} (hp:p∈F):p≤W:=(mem_filter.mp hp).2
  have one {p:ℕ} (hp:p∈F):n.factorization p=1:=by
    have pm:=supp hp
    exact simple h (mem_of_mem_erase (mem_filter.mp pm).1) (ne_of_mem_erase (mem_filter.mp pm).1)
      (fun eq=>(mem_filter.mp pm).2 (by simp [eq])) (fun eq=>(mem_filter.mp pm).2 (by simp [eq]))
  have distinct:∀p∈F,∀t∈F,∀q∈F,q∣p+1 → q∣t+1 → p=t:=by
    intro p hp t ht q hq h1 h2
    apply unique h.perfect (prime (supp hq)).1 (prime (supp hq)).2 (one hq)
      (mem_of_mem_erase (mem_filter.mp (supp hp)).1) (mem_of_mem_erase (mem_filter.mp (supp ht)).1)
    · simpa [shift,one hp,Nat.add_comm] using h1
    · simpa [shift,one ht,Nat.add_comm] using h2
  obtain ⟨N,d,pos,bound,eq⟩:=FermatWindowDenominator.cancel (pure:=U) (F:=F)
    (fun _ hp=>(prime (supp hp)).1.pos) (fun _=>width) wp size choose distinct
  exact ⟨N,d,pos,bound.trans (by rw [pow_mul];exact Nat.pow_le_pow_left bits K),eq⟩

theorem reduced {n m W K L:ℕ} (h:Branch n y m) (wp:0<W) (wide:W≤1000000000000000000)
    (size:(pure.filter (·≤W)).card ≤ K) (bits:W≤2^L):
    let F:=(ordinary n {65537,y}).filter (·≤W)
    ∃N d:ℕ,0<d ∧ d≤2^(L*K) ∧ (∏p∈F,unit p)=ratio N d:=by
  classical
  let F:=(ordinary n {65537,y}).filter (·≤W)
  let U:=pure.filter (·≤W)
  have supp {p:ℕ} (hp:p∈F):p∈ordinary n {65537,y}:=(mem_filter.mp hp).1
  have width {p:ℕ} (hp:p∈F):p≤W:=(mem_filter.mp hp).2
  have choose:∀p∈F,p∉U → ∃q∈F,q∣p+1:=by
    intro p hp exclude
    have ok:checked p:=by
      by_cases member:p∈core
      · exact data.1 p member
      · exact data.2 p (FermatSource8039Window.complete h p (mem_sdiff.mpr ⟨supp hp,member⟩) ((width hp).trans wide))
    obtain ⟨q,hq,lo,hit⟩:=ordinaryChild h (supp hp) ok (fun purep=>exclude (mem_filter.mpr ⟨purep,width hp⟩))
    exact ⟨q,mem_filter.mpr ⟨hq,lo.trans (width hp)⟩,hit⟩
  exact from_children (U:=U) h wp size bits choose

end FermatPureWindowDenominator
#print axioms FermatPureWindowDenominator.reduced
