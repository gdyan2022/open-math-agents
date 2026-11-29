import EleventhOrdinaryChoices

/-! Path and terminal estimates for the eleventh ordinary prime. Build the sibling EleventhOrdinaryChoices module first. The injective path bound is based on Adam Carter (232b59f73e) and the ordinary-prime forest of @mfmiami (0c08599768). -/

namespace ThreeChainTail
open Finset

theorem transport {S T : Finset ℕ} (sub : T ⊆ S) (g : ℕ → ℕ)
    (inside : ∀ p ∈ T, g p ∈ S) (inj : Set.InjOn g (↑T))
    {w c : ℕ → ℚ} (positive : ∀ p ∈ S, c p ≤ w p)
    (step : ∀ p ∈ T, w p ≤ w (g p) - c (g p)) :
    ∑ p ∈ S, c p ≤ ∑ p ∈ S \ T, w p := by
  have hsub : T.image g ⊆ S := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact inside p hp
  have h : ∑ p ∈ T, w p ≤ ∑ q ∈ S, (w q-c q) := calc
    _ ≤ ∑ p ∈ T, (w (g p)-c (g p)) := sum_le_sum step
    _ = ∑ q ∈ T.image g, (w q-c q) := by rw [sum_image inj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => sub_nonneg.mpr (positive q hq))
  rw [sum_sub_distrib] at h
  have split := sum_sdiff (f := w) sub
  linarith

end ThreeChainTail

/-! Possible ratios between successive ordinary prime vertices after leaving
the ten-prime core. Any odd prime in a fresh ordinary component is at least
223. The coefficient is even and equal to 2 modulo 3. -/
namespace FermatEleventhParent
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatExterior EarlierPairArithmetic.FermatActualExterior FermatEleventhFront
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)

def Shape (p q : ℕ) : Prop := q+1=2*p ∨ q+1=8*p ∨ q+1=32*p ∨ q+1=128*p ∨ 446*p≤q+1

theorem doubling {p q : ℕ} (h : Shape p q) : q+1=2*p ∨ 8*p≤q+1 := by
  unfold Shape at h
  omega

private def small : Finset ℕ := {5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,
  71,73,79,83,89,97,101,103,107,109,127,139,151,157,163,181,193,199,211}

private theorem short : ∀k:Fin 446,2∣k.val → k.val%3=2 →
    k.val=2 ∨ k.val=8 ∨ k.val=32 ∨ k.val=128 ∨ ∃r∈small,r∣k.val := by decide +kernel

theorem no_small {n q r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (spec : ∀u:ℕ,u∈S ↔ u.Prime ∧ u≠2 ∧ u^2∣n)
    (large : ∀u∈S,223≤u) (base : core⊆ordinary n S)
    (gap : ∀u∈ordinary n S,u<223 → u∈core)
    (qm : q∈ordinary n S) (out : q∉core) (rp : r.Prime) (r2 : r≠2) (rd : r∣q+1) :
    223≤r := by
  by_contra! low
  have away : r∉S := fun m=>(not_lt_of_ge (large r m)) low
  obtain ⟨closure,_,unique,_,_,_,_,_⟩ := facts
    (fun u (mu:u∈ordinary n S)=>prime mu)
    (fun _ pr dv=>kernel (fun u mu=>((spec u).mp mu).1) pr dv) (balance hn two spec)
  have rm := gap r (closure r rp r2 away q qm rd) low
  have exposed : r∈frontier core := by
    refine mem_filter.mpr ⟨rm,?_⟩
    intro v mv dv
    exact out ((unique r rp r2 away q qm v (base mv) rd dv).symm ▸ mv)
  have membership : r∈front := core_paths.2 ▸ exposed
  exact (not_lt_of_ge ((by decide : ∀u∈front,223≤u) r membership)) low

theorem parent {n p q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (spec : ∀u:ℕ,u∈S ↔ u.Prime ∧ u≠2 ∧ u^2∣n)
    (large : ∀u∈S,223≤u) (base : core⊆ordinary n S)
    (gap : ∀u∈ordinary n S,u<223 → u∈core)
    (pm : p∈ordinary n S) (qm : q∈ordinary n S) (out : q∉core)
    (pres : p%3=1) (qres : q%3=1) (dvd : p∣q+1) : Shape p q := by
  obtain ⟨k,eq⟩ := dvd
  have rp := prime pm
  have rq := prime qm
  have even := (rq.1.odd_of_ne_two rq.2).add_one.two_dvd
  have pk : ¬2∣p := by
    intro dv
    exact rp.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two rp.1).mp dv).symm
  have ek := (Nat.prime_two.dvd_mul.mp (eq ▸ even)).resolve_left pk
  have mk : k%3=2 := by
    have modEq := congrArg (fun a:ℕ => a%3) eq
    change (q+1)%3=(p*k)%3 at modEq
    rw [Nat.add_mod, Nat.mul_mod, qres, pres] at modEq
    simpa using modEq.symm
  unfold Shape
  by_cases big : 446≤k
  · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    rw [eq, Nat.mul_comm 446 p]
    exact Nat.mul_le_mul_left p big
  rcases short ⟨k,by omega⟩ ek mk with h|h|h|h|⟨r,mr,rd⟩
  · change k=2 at h
    exact Or.inl (by simpa only [h,Nat.mul_comm] using eq)
  · change k=8 at h
    exact Or.inr (Or.inl (by simpa only [h,Nat.mul_comm] using eq))
  · change k=32 at h
    exact Or.inr (Or.inr (Or.inl (by simpa only [h,Nat.mul_comm] using eq)))
  · change k=128 at h
    exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [h,Nat.mul_comm] using eq))))
  · have rr := (by decide +kernel : ∀u∈small,u.Prime ∧ u≠2 ∧ u<223) r mr
    have div : r∣q+1 := eq ▸ rd.mul_left p
    exact ((not_lt_of_ge (no_small hn two spec large base gap qm out rr.1 rr.2.1 div)) rr.2.2).elim

end FermatEleventhParent

/-! Compute a certified upper bound for a path from a specified ordinary
prime. The Boolean may reject composite or otherwise excluded parent primes.
At any chosen depth the unexpanded end uses the dyadic geometric bound. -/
namespace FermatEleventhPotential
open FermatEleventhParent

def tail (p : ℕ) : ℚ := 2/((p:ℚ)-1)

private def arm (ok : ℕ→Bool) (price : ℕ→ℚ) (p c : ℕ) : ℚ :=
  if ok (c*p-1) then price (c*p-1) else 0

private def upper (ok : ℕ→Bool) (price : ℕ→ℚ) (p : ℕ) : ℚ :=
  max (tail (446*p-1)) (max (arm ok price p 2)
    (max (arm ok price p 8) (max (arm ok price p 32) (arm ok price p 128))))

def value (ok : ℕ→Bool) : ℕ→ℕ→ℚ
  | 0, p => tail p
  | k+1, p =>
    min (value ok k p) (1/(p:ℚ)+upper ok (value ok k) p)

private theorem anti {p q : ℕ} (p2 : 2≤p) (le : p≤q) : tail q≤tail p := by
  unfold tail
  have pos : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have order : (p:ℚ)≤q := by exact_mod_cast le
  apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
  linarith

private theorem tail_step {p q : ℕ} (p2 : 2≤p) (twice : 2*p≤q+1) :
    1/(p:ℚ)+tail q≤tail p := by
  have hp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  have hq : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
  have ge : 2*(p:ℚ)≤q+1 := by exact_mod_cast twice
  have t : 2/((q:ℚ)-1) ≤ 1/((p:ℚ)-1) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  have u : 1/(p:ℚ) ≤ 1/((p:ℚ)-1) := one_div_le_one_div_of_le (by linarith) (by linarith)
  unfold tail
  calc _ ≤ 1/((p:ℚ)-1)+1/((p:ℚ)-1) := add_le_add u t
       _ = _ := by ring

theorem value_le_tail (ok : ℕ→Bool) (k p : ℕ) : value ok k p ≤ tail p := by
  induction k with
  | zero => exact le_rfl
  | succ i ih => exact (min_le_left _ _).trans ih

theorem charge (ok : ℕ→Bool) (k : ℕ) {p : ℕ} (p2 : 2≤p) :
    1/(p:ℚ) ≤ value ok k p := by
  have hp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
  induction k with
  | zero =>
    change 1/(p:ℚ) ≤ 2/((p:ℚ)-1)
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  | succ k ih =>
    apply le_min ih
    have cp : (1:ℚ)<(446*p-1:ℕ) := by exact_mod_cast (show 1<446*p-1 by omega)
    have nonneg : 0≤tail (446*p-1) := div_nonneg (by norm_num) (by linarith)
    exact le_add_of_nonneg_right (nonneg.trans (le_max_left _ _))

private theorem arm_le (ok : ℕ→Bool) (price : ℕ→ℚ) (p : ℕ) {c : ℕ}
    (code : c=2 ∨ c=8 ∨ c=32 ∨ c=128) : arm ok price p c ≤ upper ok price p := by
  unfold upper
  apply le_max_of_le_right
  rcases code with rfl|rfl|rfl|rfl
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))

theorem step (ok : ℕ→Bool) (k : ℕ) {p q : ℕ} (p2 : 2≤p)
    (valid : ok q=true) (shape : Shape p q) :
    1/(p:ℚ)+value ok k q ≤ value ok k p := by
  induction k with
  | zero =>
    apply tail_step p2
    rcases doubling shape with eq|le <;> omega
  | succ k ih =>
    have prev : value ok (k+1) q ≤ value ok k q := min_le_left _ _
    apply le_min ((add_le_add le_rfl prev).trans ih)
    apply add_le_add le_rfl
    have at_arm (c : ℕ) (code : c=2 ∨ c=8 ∨ c=32 ∨ c=128) (eq : q+1=c*p) :
        value ok (k+1) q ≤ upper ok (value ok k) p := by
      have which : c*p-1=q := by omega
      have h := arm_le ok (value ok k) p code
      rw [arm,which,if_pos valid] at h
      exact prev.trans h
    rcases shape with two|eight|thirty|other|big
    · exact at_arm 2 (by decide) two
    · exact at_arm 8 (by decide) eight
    · exact at_arm 32 (by decide) thirty
    · exact at_arm 128 (by decide) other
    · exact (value_le_tail ok _ q).trans
        ((anti (by omega : 2≤446*p-1) (by omega : 446*p-1≤q)).trans (le_max_left _ _))

end FermatEleventhPotential

/-! Certificate for the direct y-terminal contribution to the first ordinary
prime outside the ten-prime core. Each rational comparison is exact. -/
namespace FermatEleventhBudget
open FermatEleventhPotential
def wheel : ℕ := 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910
def ok (p:ℕ) : Bool := decide (p.Coprime wheel)

set_option maxRecDepth 4000 in
private theorem wheel_dvd : wheel∣Nat.factorial 997 := by
  rw [Nat.factorial_eq_factorialBinarySplitting]
  decide +kernel

theorem ok_prime {p:ℕ} (hp:p.Prime) (lo:997<p) : ok p=true :=
  decide_eq_true (hp.coprime_iff_not_dvd.mpr fun h=>Nat.not_le_of_gt lo (hp.dvd_factorial.mp (h.trans wheel_dvd)))

def height (x y:ℕ) :=
  let h := if y%3=1 then 2*y else 4*y
  if h≤x then 4*h else h

def price (p:ℕ) : ℚ := if ok p then value ok 2 p else 0
def geometric (h:ℕ) : ℚ := 8/(3*((h:ℚ)-2))
def narrow (h:ℕ) : ℚ := price (h-1) + price (4*h-1) + geometric (16*h)
def target (b:ℕ) : ℚ := (b:ℚ)/1000000000
def coarse (b h:ℕ) : Bool := decide (8*1000000000≤b*(3*(h-2)))
def test (x b y:ℕ) : Bool :=
  let h := height x y
  coarse b h || !ok y || decide (narrow h ≤ target b)

theorem shape (x y:ℕ) : 2*y≤height x y := by
  unfold height
  split <;> (dsimp only; split <;> omega)

theorem coarse_sound {b h:ℕ} (pos:2<h) (pass:coarse b h=true) :
    geometric h ≤ target b := by
  have nat : 8*1000000000≤b*(3*(h-2)) := of_decide_eq_true pass
  have hp : (2:ℚ)<h := by exact_mod_cast pos
  unfold geometric target
  apply (div_le_div_iff₀ (by linarith : (0:ℚ)<3*((h:ℚ)-2)) (by norm_num)).mpr
  simpa only [Nat.cast_mul,Nat.cast_sub (by omega : 2≤h),Nat.cast_ofNat]
    using (show (((8*1000000000:ℕ):ℚ))≤((b*(3*(h-2)):ℕ):ℚ) by exact_mod_cast nat)

theorem read {x b y:ℕ} (yp:y.Prime) (lo:997<y) (pass:test x b y=true) :
    geometric (height x y)≤target b ∨ narrow (height x y)≤target b := by
  have big:=shape x y
  simp only [test,Bool.or_eq_true] at pass
  rcases pass with (h|h)|h
  · exact Or.inl (coarse_sound (by omega) h)
  · simp [ok_prime yp lo] at h
  · exact Or.inr (of_decide_eq_true h)

def block (x b start:ℕ) : Prop := ∀ i:Fin 500,test x b (start+i.val)=true
instance (x b start:ℕ) : Decidable (block x b start) := by unfold block; infer_instance
end FermatEleventhBudget

/-! Finite reciprocal sums for one fixed odd part of a shifted ordinary
prime. The optional two initial terms use the path potential itself.
The rest of the fourfold sequence uses its geometric tail. -/
namespace FermatEleventhSeries
open Finset

def series (H : ℕ) : ℚ := 8/(3*((H:ℚ)-2))
def gate (ok : ℕ→Bool) (w : ℕ→ℚ) (q : ℕ) : ℚ := if ok q then w q else 0
def firstHeight (u : ℕ) := if u%3=1 then 2*u else 4*u
def height (X u : ℕ) := if firstHeight u≤X+1 then 4*firstHeight u else firstHeight u

theorem advance {H q : ℕ} (rep : ∃i:ℕ,q+1=H*4^i) (ne : q+1≠H) :
    ∃i:ℕ,q+1=(4*H)*4^i := by
  obtain ⟨i,eq⟩ := rep
  cases i with
  | zero => exact (ne (by simpa using eq)).elim
  | succ i => exact ⟨i,by rw [eq,pow_succ]; ring⟩

theorem from_dyadic {q j u : ℕ} (pos : 0<j) (res : q%3=1) (fac : q+1=2^j*u) :
    ∃i:ℕ,q+1=firstHeight u*4^i := by
  have four (k : ℕ) : 4^k%3=1 := by
    have v : 4^k ≡ 1^k [MOD 3] := (show 4≡1 [MOD 3] by decide).pow k
    change 4^k%3=(1^k)%3 at v
    simpa using v
  have parts : (∃k:ℕ,j=2*k+1) ∨ (∃k:ℕ,j=2*k+2) := by
    by_cases d : j%2=1
    · exact Or.inl ⟨j/2,by omega⟩
    · exact Or.inr ⟨j/2-1,by omega⟩
  rcases parts with ⟨k,e⟩|⟨k,e⟩
  · have eq : q+1=2*u*4^k := by rw [fac,e,pow_succ,pow_mul]; ring
    have m := congrArg (fun v:ℕ=>v%3) eq
    change (q+1)%3=(2*u*4^k)%3 at m
    rw [Nat.add_mod, Nat.mul_mod (2*u), four, Nat.mul_mod 2, res] at m
    have rr : u%3=1 := by omega
    exact ⟨k,by simpa [firstHeight,rr] using eq⟩
  · have eq : q+1=4*u*4^k := by rw [fac,e,pow_add,pow_mul]; ring
    have m := congrArg (fun v:ℕ=>v%3) eq
    change (q+1)%3=(4*u*4^k)%3 at m
    rw [Nat.add_mod, Nat.mul_mod (4*u), four, Nat.mul_mod 4, res] at m
    have rr : u%3≠1 := by omega
    exact ⟨k,by simpa [firstHeight,rr] using eq⟩

theorem from_cut {X q j u : ℕ} (cut : X<q) (pos : 0<j) (res : q%3=1)
    (fac : q+1=2^j*u) : ∃i:ℕ,q+1=height X u*4^i := by
  have rep := from_dyadic pos res fac
  unfold height
  split
  · next le => exact advance rep (by omega)
  · exact rep

private theorem quarters (J : Finset ℕ) : ∑i∈J,(1/4:ℚ)^i ≤ 4/3 := by
  let N := J.sup id+1
  have sub : J⊆range N := by
    intro k mk
    have h : k≤J.sup id := Finset.le_sup (f:=id) mk
    exact mem_range.mpr (by dsimp [N]; omega)
  calc _ ≤ ∑i∈range N,(1/4:ℚ)^i := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)
       _ ≤ (1/4:ℚ)^0/(1-1/4) := by simpa using
             (geom_sum_Ico_le_of_lt_one (by norm_num : 0≤(1/4:ℚ)) (by norm_num : (1/4:ℚ)<1)
               (m:=0) (n:=N))
       _ = _ := by norm_num

private theorem term_bound {H q i : ℕ} (large : 2<H) (eq : q+1=H*4^i) :
    2/((q:ℚ)-1) ≤ (2/((H:ℚ)-2))*(1/4:ℚ)^i := by
  have h : (2:ℚ)<H := by exact_mod_cast large
  have power : (1:ℚ)≤4^i := one_le_pow₀ (by norm_num)
  have realEq : (q:ℚ)+1=(H:ℚ)*4^i := by exact_mod_cast eq
  have den : ((H:ℚ)-2)*4^i ≤ (q:ℚ)-1 := by nlinarith only [realEq,power]
  have low : 0<((H:ℚ)-2)*4^i := mul_pos (by linarith) (by positivity)
  calc _ ≤ 2/(((H:ℚ)-2)*4^i) := div_le_div_of_nonneg_left (by norm_num) low den
       _ = _ := by rw [div_pow,one_pow,div_mul_div_comm,mul_one]

theorem geometric {L : Finset ℕ} {H : ℕ} {w : ℕ→ℚ} (large : 2<H)
    (rep : ∀q∈L,∃i:ℕ,q+1=H*4^i) (price : ∀q∈L,w q≤2/((q:ℚ)-1)) :
    ∑q∈L,w q ≤ series H := by
  classical
  let idx (q : ℕ) := if h:q∈L then Classical.choose (rep q h) else 0
  have eq (q : ℕ) (mq : q∈L) : q+1=H*4^(idx q) := by
    simpa only [idx,dif_pos mq] using Classical.choose_spec (rep q mq)
  have inj : Set.InjOn idx (↑L) := by
    intro q mq v mv same
    have h := eq q mq
    rw [same,←eq v mv] at h
    omega
  let c : ℚ := 2/((H:ℚ)-2)
  have H2 : (2:ℚ)<H := by exact_mod_cast large
  have cp : 0≤c := div_nonneg (by norm_num) (by linarith)
  calc _ ≤ ∑q∈L,c*(1/4:ℚ)^idx q := sum_le_sum fun q mq=>(price q mq).trans (term_bound large (eq q mq))
       _ = ∑j∈L.image idx,c*(1/4:ℚ)^j := (sum_image (f:=fun j=>c*(1/4:ℚ)^j) inj).symm
       _ = c*∑j∈L.image idx,(1/4:ℚ)^j := (mul_sum _ _ _).symm
       _ ≤ c*(4/3) := mul_le_mul_of_nonneg_left (quarters _) cp
       _ = series H := by dsimp [c,series]; field_simp; ring

private theorem peel {L : Finset ℕ} {H : ℕ} {w : ℕ→ℚ} {ok : ℕ→Bool} (large : 2<H)
    (rep : ∀q∈L,∃i:ℕ,q+1=H*4^i) (accepted : ∀q∈L,ok q=true)
    (nonneg : 0≤w (H-1)) :
    (∑q∈L,w q) ≤ gate ok w (H-1)+(∑q∈L.erase (H-1),w q) ∧
      ∀q∈L.erase (H-1),∃i:ℕ,q+1=(4*H)*4^i := by
  constructor
  · by_cases found : H-1∈L
    · rw [gate,if_pos (accepted _ found),add_comm,sum_erase_add _ _ found]
    · rw [erase_eq_of_notMem found]
      have positive : 0≤gate ok w (H-1) := by unfold gate; split <;> simp_all
      linarith only [positive]
  · intro q mq
    exact advance (rep q (mem_of_mem_erase mq)) (by have := ne_of_mem_erase mq; omega)

theorem selective {L : Finset ℕ} {H : ℕ} {w : ℕ→ℚ} {ok : ℕ→Bool} (large : 2<H)
    (rep : ∀q∈L,∃i:ℕ,q+1=H*4^i) (price : ∀q∈L,w q≤2/((q:ℚ)-1))
    (accepted : ∀q∈L,ok q=true) (h0 : 0≤w (H-1)) (h1 : 0≤w (4*H-1)) :
    ∑q∈L,w q ≤ gate ok w (H-1)+gate ok w (4*H-1)+series (16*H) := by
  obtain ⟨s0,remainder⟩ := peel large rep accepted h0
  obtain ⟨s1,last⟩ := peel (H:=4*H) (by omega) remainder
    (fun q mq=>accepted q (mem_of_mem_erase mq)) h1
  have final := geometric (H:=4*(4*H)) (by omega) last
    (fun q mq=>price q (mem_of_mem_erase (mem_of_mem_erase mq)))
  rw [show 4*(4*H)=16*H by ring] at final
  linarith only [s0,s1,final]

end FermatEleventhSeries

/-! The Mersenne leaves contribute at most 2926 parts per billion. Leaves
whose odd part is the fixed Fermat prime 65537 contribute at most 4060,
and those with a partner at least 167772161 contribute at most 12. -/
namespace FermatEleventhFixedLeaves
open Finset FermatEleventhPotential
open FermatEleventhBudget (ok price target)
open FermatEleventhSeries (series firstHeight)

private theorem ratio_shift {H q i d : ℕ} (eq : q+1=H*4^i) (lo : d ≤ i) :
    ∃k:ℕ,q+1=(H*4^d)*4^k := by
  refine ⟨i-d,?_⟩
  rw [Nat.mul_assoc,←pow_add,Nat.add_sub_of_le lo]
  exact eq

private theorem mcheck : ∀k:Fin 15,
    let p:=2*4^k.val-1
    155383<p → p=524287 ∨ ∃d∈({7,31,47,233}:Finset ℕ),1<d ∧ d<p ∧ d∣p := by decide +kernel

private theorem zcheck : ∀k:Fin 6,
    let p:=262148*4^k.val-1
    p=262147 ∨ ∃d∈({13,19,37,53,3079}:Finset ℕ),1<d ∧ d<p ∧ d∣p := by decide +kernel

theorem mersenne_shape {q : ℕ} (qp : q.Prime) (lo : 155383<q) (res : q%3=1)
    (power : ∃j:ℕ,q+1=2^j) : q=524287 ∨ ∃k:ℕ,q+1=2^31*4^k := by
  obtain ⟨j,eq⟩ := power
  have jp : 0<j := by
    by_contra! bad
    have z : j=0 := by omega
    rw [z,pow_zero] at eq
    omega
  obtain ⟨k,h⟩ := FermatEleventhSeries.from_dyadic (u:=1) jp res (by simpa using eq)
  change q+1=2*4^k at h
  by_cases large : 15≤k
  · right
    exact ratio_shift h large
  have checked := mcheck ⟨k,by omega⟩
  change 155383<2*4^k-1 → 2*4^k-1=524287 ∨
      ∃d∈({7,31,47,233}:Finset ℕ),1<d ∧ d<2*4^k-1 ∧ d∣2*4^k-1 at checked
  rw [show 2*4^k-1=q by omega] at checked
  rcases checked lo with yes|⟨r,_,one,sm,dv⟩
  · exact Or.inl yes
  · rcases (Nat.dvd_prime qp).mp dv with h|h <;> omega

set_option maxHeartbeats 1000000 in
theorem low_z_shape {q : ℕ} (qp : q.Prime) (res : q%3=1)
    (power : ∃j:ℕ,0<j ∧ q+1=2^j*65537) : q=262147 ∨ ∃k:ℕ,q+1=(2^14*65537)*4^k := by
  obtain ⟨j,pos,eq⟩ := power
  obtain ⟨k,h⟩ := FermatEleventhSeries.from_dyadic pos res eq
  rw [show firstHeight 65537=262148 by decide +kernel] at h
  by_cases large : 6≤k
  · right
    have result := ratio_shift h large
    rwa [show (262148:ℕ)*4^6=2^14*65537 by decide +kernel] at result
  have checked := zcheck ⟨k,by omega⟩
  change 262148*4^k-1=262147 ∨
      ∃d∈({13,19,37,53,3079}:Finset ℕ),1<d ∧ d<262148*4^k-1 ∧ d∣262148*4^k-1 at checked
  rw [←h,Nat.add_sub_cancel] at checked
  rcases checked with yes|⟨r,_,one,sm,dv⟩
  · exact Or.inl yes
  · rcases (Nat.dvd_prime qp).mp dv with h|h <;> omega

private theorem price_nonneg {p : ℕ} (p2 : 2≤p) : 0≤price p := by
  unfold FermatEleventhBudget.price
  split
  · exact (by positivity : 0≤1/(p:ℚ)).trans (charge ok 2 p2)
  · exact le_rfl

private theorem split_one {U : Finset ℕ} {p H : ℕ} (p2 : 2≤p) (big : 2<H)
    (prime : ∀q∈U,q.Prime ∧ 997<q)
    (rep : ∀q∈U,q=p ∨ ∃k:ℕ,q+1=H*4^k) :
    ∑q∈U,value ok 2 q ≤ price p+series H := by
  have tail := FermatEleventhSeries.geometric (w:=value ok 2) (L:=U.erase p) big
    (fun q mq=>(rep q (mem_of_mem_erase mq)).resolve_left (ne_of_mem_erase mq))
    (fun q _=>value_le_tail ok 2 q)
  by_cases found : p∈U
  · have pm := prime p found
    have eq : price p=value ok 2 p := if_pos (FermatEleventhBudget.ok_prime pm.1 pm.2)
    rw [eq]
    have sum := sum_erase_add U (value ok 2) found
    linarith only [tail,sum]
  · rw [erase_eq_of_notMem found] at tail
    linarith only [tail,price_nonneg p2]

theorem mersenne {U : Finset ℕ} (prime : ∀q∈U,q.Prime ∧ 155383<q ∧ q%3=1)
    (power : ∀q∈U,∃j:ℕ,q+1=2^j) : ∑q∈U,value ok 2 q ≤ target 2926 := by
  have h := split_one (p:=524287) (H:=2^31) (by decide) (by decide)
    (fun q (mq:q∈U)=>⟨(prime q mq).1,by have := (prime q mq).2.1; omega⟩)
    (fun q mq=>mersenne_shape (prime q mq).1 (prime q mq).2.1 (prime q mq).2.2 (power q mq))
  exact h.trans (by decide +kernel)

theorem low_z {U : Finset ℕ} (prime : ∀q∈U,q.Prime ∧ 997<q ∧ q%3=1)
    (power : ∀q∈U,∃j:ℕ,0<j ∧ q+1=2^j*65537) : ∑q∈U,value ok 2 q ≤ target 4060 := by
  have h := split_one (p:=262147) (H:=2^14*65537) (by decide) (by decide)
    (fun q (mq:q∈U)=>⟨(prime q mq).1,(prime q mq).2.1⟩)
    (fun q mq=>low_z_shape (prime q mq).1 (prime q mq).2.2 (power q mq))
  exact h.trans (by decide +kernel)

theorem high_z {z : ℕ} {U : Finset ℕ} (large : 167772161≤z) (res : ∀q∈U,q%3=1)
    (power : ∀q∈U,∃j:ℕ,0<j ∧ q+1=2^j*z) : ∑q∈U,value ok 2 q ≤ target 12 := by
  have start : 2*z≤firstHeight z := by unfold firstHeight; split <;> omega
  have first : 335544322≤firstHeight z := by omega
  have upper := FermatEleventhSeries.geometric (w:=value ok 2) (L:=U) (H:=firstHeight z)
    (by omega) (fun q mq=>by
      obtain ⟨j,jp,eq⟩ := power q mq
      exact FermatEleventhSeries.from_dyadic jp (res q mq) eq) (fun q _=>value_le_tail ok 2 q)
  have cast : (335544322:ℚ)≤firstHeight z := by exact_mod_cast first
  apply upper.trans
  change 8/(3*((firstHeight z:ℚ)-2))≤12/1000000000
  apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
  linarith

end FermatEleventhFixedLeaves

/-! Apply the numerical budget for a single exceptional base to all its
actual ordinary leaves, including the case when the first candidate is
exactly one greater than the supplied lower cutoff. -/
namespace FermatEleventhSingleY
open Finset FermatEleventhPotential
open FermatEleventhBudget (height ok price target)

theorem linear {X y b : ℕ} {U : Finset ℕ}
    (pass : FermatEleventhBudget.geometric (height X y)≤target b ∨
      FermatEleventhBudget.narrow (height X y)≤target b) (yl : 997<y)
    (prime : ∀q∈U,q.Prime ∧ 997<q ∧ X≤q ∧ q%3=1)
    (power : ∀q∈U,∃j:ℕ,0<j ∧ q+1=2^j*y) :
    ∑q∈U,value ok 2 q≤target b := by
  let H := height X y
  have big : 2<H := by have := FermatEleventhBudget.shape X y; dsimp only [H]; omega
  have rep (q : ℕ) (mq : q∈U) : ∃i:ℕ,q+1=H*4^i := by
    obtain ⟨j,pos,eq⟩ := power q mq
    have row := FermatEleventhSeries.from_dyadic pos (prime q mq).2.2.2 eq
    change ∃i:ℕ,q+1=(if FermatEleventhSeries.firstHeight y≤X then
      4*FermatEleventhSeries.firstHeight y else FermatEleventhSeries.firstHeight y)*4^i
    split
    · next le => exact FermatEleventhSeries.advance row (by have := (prime q mq).2.2.1; omega)
    · exact row
  have good (q : ℕ) (mq : q∈U) := FermatEleventhBudget.ok_prime (prime q mq).1 (prime q mq).2.1
  have nonneg (q : ℕ) (q2 : 2≤q) : 0≤value ok 2 q :=
    (by positivity : 0≤1/(q:ℚ)).trans (charge ok 2 q2)
  rcases pass with coarse|narrow
  · exact (FermatEleventhSeries.geometric (w:=value ok 2) big rep
             (fun q _=>value_le_tail ok 2 q)).trans coarse
  · exact (FermatEleventhSeries.selective (w:=value ok 2) big rep
      (fun q _=>value_le_tail ok 2 q) good (nonneg _ (by omega)) (nonneg _ (by omega))).trans narrow

end FermatEleventhSingleY

/-! Bounding terminals whose odd part contains at least two prime factors
with multiplicity. The individual odd parts y and z have been removed. -/
namespace FermatEleventhMixed
open Finset EarlierPairArithmetic.FermatSmoothLeaves EarlierPairArithmetic.FermatExterior

private theorem mixed_parts {S U:Finset ℕ} (sprime:∀p∈S,p.Prime)
    (dis:Disjoint S U) (smooth:∀u∈U,1<u ∧ ∀p:ℕ,p.Prime → p∣u → p∈S)
    (small:(∑p∈S,invN p)<1) :
    (∑u∈U,invN u) ≤ (∑p∈S,invN p)^2/(1-∑p∈S,invN p) := by
  have all : ∀u∈S∪U,1<u ∧ ∀p:ℕ,p.Prime → p∣u → p∈S := by
    intro u mu
    rcases mem_union.mp mu with ms|mt
    · refine ⟨(sprime u ms).one_lt,fun p pp dv=>?_⟩
      exact ((Nat.prime_dvd_prime_iff_eq pp (sprime u ms)).mp dv).symm ▸ ms
    · exact smooth u mt
  have h:=reciprocals all small
  rw [sum_union dis] at h
  have pos:=sub_pos.mpr small
  have hh:=(le_div_iff₀ pos).mp h
  apply (le_div_iff₀ pos).mpr
  nlinarith only [hh]

private theorem halves (J:Finset ℕ) : (∑i∈J,(1/2:ℚ)^i)≤2 := by
  let n:=J.sup id+1
  have sub:J⊆range n:=fun i hi=>mem_range.mpr (Nat.lt_succ_of_le (show i≤J.sup id from le_sup (f:=id) hi))
  calc _ ≤ ∑i∈range n,(1/2:ℚ)^i := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)
       _ ≤ (1/2:ℚ)^0/(1-1/2) := by simpa using (geom_sum_Ico_le_of_lt_one
             (by norm_num : 0≤(1/2:ℚ)) (by norm_num : (1/2:ℚ)<1) (m:=0) (n:=n))
       _ = _ := by norm_num

theorem mixed28 {y z:ℕ} (ne:y≠z) (yp:y.Prime) (zp:z.Prime) (yl:25000≤y) (zl:25000≤z)
    (L:Finset ℕ) (lo:∀q∈L,3≤q) (leaf:∀q∈L,2∣q+1 ∧ oddPart q≠1 ∧
      ∀r:ℕ,r.Prime → r≠2 → r∣q+1 → r∈({y,z}:Finset ℕ))
    (except:∀q∈L,oddPart q∉({y,z}:Finset ℕ)) {w:ℕ→ℚ}
    (bound:∀q∈L,w q≤2/((q:ℚ)-1)) : (∑q∈L,w q)≤28/1000000000 := by
  let S:Finset ℕ:={y,z}
  let U:=L.image oddPart
  let j:=fun q:ℕ=>(q+1).factorization 2 - 1
  let J:=L.image j
  let code:=fun q:ℕ=>(oddPart q,j q)
  let f:=fun x:ℕ×ℕ=>invN x.1*(1/2:ℚ)^x.2
  have smooth : ∀u∈U,1<u ∧ ∀r:ℕ,r.Prime → r∣u → r∈S := by
    intro u mu
    obtain ⟨q,mq,rfl⟩:=mem_image.mp mu
    have nz: q+1≠0 := Nat.succ_ne_zero q
    have pos : 0<oddPart q := Nat.ordCompl_pos 2 nz
    refine ⟨by have:=(leaf q mq).2.1; omega,fun r rp dv=>(leaf q mq).2.2 r rp ?_ ?_⟩
    · rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two nz dv
    · exact dv.trans (Nat.ordCompl_dvd (q+1) 2)
  have dis:Disjoint S U := by
    apply disjoint_left.mpr
    intro u ms mu
    obtain ⟨q,mq,rfl⟩:=mem_image.mp mu
    exact except q mq ms
  have hS:∀p∈S,p.Prime:=by simp [S,yp,zp]
  have sy:invN y ≤ 1/25000 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast yl)
  have sz:invN z ≤ 1/25000 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast zl)
  let v:=∑p∈S,invN p
  have vRam : v≤2/25000 := by simp [v,S,ne]; linarith
  have v0:0≤v:=sum_nonneg (fun p _=>by unfold invN; positivity)
  have uv:=mixed_parts hS dis smooth (by change v<1; linarith)
  change (∑u∈U,invN u) ≤ v^2/(1-v) at uv
  have maxU:(∑u∈U,invN u)≤7/1000000000 := by
    apply uv.trans
    apply (div_le_iff₀ (by linarith : 0<1-v)).mpr
    nlinarith only [mul_self_le_mul_self v0 vRam,vRam]
  have decode (q:ℕ) (mq:q∈L) : q+1=(2:ℕ)^(j q+1)*oddPart q := by
    have positive:=Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) (leaf q mq).1
    have eq:j q+1=(q+1).factorization 2:=Nat.sub_add_cancel positive
    rw [eq]; exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
  have inject:Set.InjOn code L:=by
    intro q qm r rm same
    have c:=congrArg Prod.fst same
    have i:=congrArg Prod.snd same
    change oddPart q=oddPart r at c
    change j q=j r at i
    have eq:=decode q qm
    rw [c,i,←decode r rm] at eq; omega
  have sub:L.image code⊆U×ˢJ:=by
    intro a ma
    obtain ⟨q,mq,rfl⟩:=mem_image.mp ma
    exact mem_product.mpr ⟨mem_image_of_mem oddPart mq,mem_image_of_mem j mq⟩
  have price (q:ℕ) (mq:q∈L) : w q≤2*f (code q) := by
    have q3 : (3:ℚ)≤q:=by exact_mod_cast lo q mq
    have eq:(q:ℚ)+1=2^(j q+1)*(oddPart q:ℚ):=by exact_mod_cast decode q mq
    have pos:0<(oddPart q:ℚ):=by exact_mod_cast Nat.ordCompl_pos 2 (Nat.succ_ne_zero q)
    have one : f (code q)=2/((q:ℚ)+1) := by
      dsimp only [f,code,invN]
      rw [eq,pow_succ,div_pow,one_pow]
      field_simp
      <;> ring
    rw [one]
    exact (bound q mq).trans (by rw [mul_div_assoc']; apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr; linarith)
  have transfer : (∑q∈L,w q)≤2*((∑u∈U,invN u)*(∑k∈J,(1/2:ℚ)^k)) := by
    calc _ ≤ ∑q∈L,2*f (code q) := sum_le_sum price
         _ = 2*(∑a∈L.image code,f a) := by rw [mul_sum,sum_image inject]
         _ ≤ 2*(∑a∈U×ˢJ,f a) := mul_le_mul_of_nonneg_left
             (sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _=>by dsimp [f,invN]; positivity))
             (by norm_num)
         _ = _ := by rw [sum_product]; simp only [f,←mul_sum,←sum_mul]
  have scale:=mul_le_mul maxU (halves J) (sum_nonneg (fun _ _=>by positivity)) (by norm_num)
  linarith

theorem mixed {y z:ℕ} (ne:y≠z) (yp:y.Prime) (zp:z.Prime) (yl:25000≤y) (zl:25000≤z)
    (L:Finset ℕ) (lo:∀q∈L,3≤q) (leaf:∀q∈L,2∣q+1 ∧ oddPart q≠1 ∧
      ∀r:ℕ,r.Prime → r≠2 → r∣q+1 → r∈({y,z}:Finset ℕ))
    (except:∀q∈L,oddPart q∉({y,z}:Finset ℕ)) {w:ℕ→ℚ}
    (bound:∀q∈L,w q≤2/((q:ℚ)-1)) : (∑q∈L,w q)≤30/1000000000 :=
  (mixed28 ne yp zp yl zl L lo leaf except bound).trans (by norm_num)

end FermatEleventhMixed

/-! The ten ordinary core primes and the three nonsimple components leave
at least 20.1 parts per million in reciprocal mass outside the core. -/
namespace FermatEleventhAbundance
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatSmoothLeaves

private theorem productBound (f:ℕ→ℚ) (S:Finset ℕ) (nn:∀p,0≤f p) :
    (∏p∈S,(1+f p))*(1-∑p∈S,f p)≤1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T notin ih =>
    rw [prod_insert notin,sum_insert notin]
    let u:=∑q∈T,f q
    let v:=∏q∈T,(1+f q)
    have hu:0≤u:=sum_nonneg fun q _=>nn q
    have hv:0≤v:=prod_nonneg fun q _=>by linarith only [nn q]
    have leftover:=mul_nonneg (mul_nonneg hv (nn p)) (add_nonneg hu (nn p))
    change v*(1-u)≤1 at ih
    change (1+f p)*v*(1-(f p+u))≤1
    nlinarith only [ih,leftover]

private theorem normalized {n:ℕ} {S:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (two:2∣n) (spec:∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) :
    (1+1/(2:ℚ)^n.factorization 2)*((shifted n S:ℚ)/(powers n S:ℚ))*
      (∏p∈ordinary n S,(1+1/(p:ℚ)))=2 := by
  let P:=ordinary n S
  let b:ℚ:=2^n.factorization 2
  have b0:b≠0:=by dsimp [b]; positivity
  have d0:(powers n S:ℚ)≠0:=by
    exact_mod_cast (prod_ne_zero_iff.mpr fun p mp=>pow_ne_zero _ (((spec p).mp mp).1.ne_zero) :
      (∏p∈S,p^n.factorization p)≠0)
  have pos (p:ℕ) (mp:p∈P) : (p:ℚ)≠0 := by exact_mod_cast (prime mp).1.ne_zero
  have den:(∏p∈P,(p:ℚ))≠0:=prod_ne_zero_iff.mpr pos
  have one (q:ℚ) (nz:q≠0) : 1+1/q=(q+1)/q := by field_simp
  have usual : (∏p∈P,(1+1/(p:ℚ)))=(∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := by
    rw [←prod_div_distrib]; exact prod_congr rfl (fun p mp=>one _ (pos p mp))
  have eq:=balance hn two spec
  have eqrat : (b+1)*(shifted n S:ℚ)*(∏p∈P,((p:ℚ)+1))=
      b*2*(powers n S:ℚ)*(∏p∈P,(p:ℚ)) := by
    rw [pow_succ] at eq
    have cast := congrArg (fun k:ℕ=>(k:ℚ)) eq
    push_cast at cast
    exact cast
  change (1+1/b)*((shifted n S:ℚ)/(powers n S:ℚ))*(∏p∈P,(1+1/(p:ℚ)))=2
  rw [one _ b0,usual,div_mul_div_comm,div_mul_div_comm,div_eq_iff (mul_ne_zero (mul_ne_zero b0 d0) den)]
  linarith only [eqrat]

theorem gap {n y z:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀p:ℕ,p∈({y,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ne:y≠z) (yl:25000≤y) (zl:25000≤z) (a48:48≤n.factorization 2)
    (known:core⊆ordinary n {y,z}) :
    20100/1000000000 < ∑p∈ordinary n {y,z}\core,1/(p:ℚ) := by
  by_contra! bad
  let S:Finset ℕ:={y,z}
  let P:=ordinary n S
  let X:=P\core
  let f:=fun p:ℕ=>1/(p:ℚ)
  have hsum:(∑p∈S,invN p)≤2/25000:=by
    have hy:invN y≤1/25000:=one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast yl)
    have hz:invN z≤1/25000:=one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast zl)
    simp [S,ne]; linarith
  have rep:=coefficient hn spec hsum (by norm_num)
  have a_bound:(1+1/(2:ℚ)^n.factorization 2)≤1+1/(2:ℚ)^48:=by
    gcongr <;> norm_num
  have ratio:=normalized hn two spec
  have core_prod:(∏p∈core,(1+f p))=(68719476736/34360432957:ℚ):=by decide +kernel
  have full:=prod_sdiff (f:=fun p=>1+f p) known
  change (∏p∈X,(1+f p))*(∏p∈core,(1+f p))=∏p∈P,(1+f p) at full
  have xb:=productBound f X (fun p=>by dsimp [f]; positivity)
  have xp:0≤∏p∈X,(1+f p):=prod_nonneg (fun p _=>by dsimp [f]; positivity)
  have xle:(∏p∈X,(1+f p))≤1/(1-20100/1000000000):=by
    apply (le_div_iff₀ (by norm_num)).mpr
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left bad 1) xp).trans xb
  change (1+1/(2:ℚ)^n.factorization 2)*((shifted n S:ℚ)/(powers n S:ℚ))*(∏p∈P,(1+f p))=2 at ratio
  rw [←full,core_prod] at ratio
  have bound : (1+1/(2:ℚ)^n.factorization 2)*((shifted n S:ℚ)/(powers n S:ℚ))*
      ((∏p∈X,(1+f p))*(68719476736/34360432957:ℚ)) ≤
      (1+1/(2:ℚ)^48)*(1/(1-(2/25000:ℚ)*(2/25000)))*((1/(1-20100/1000000000))*(68719476736/34360432957:ℚ)) := by
    gcongr <;> first | exact rep | exact a_bound | exact xle | positivity
  rw [ratio] at bound
  norm_num at bound

theorem ratio_formula {n:ℕ} {S:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (two:2∣n) (spec:∀p:ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) :
    (1+1/(2:ℚ)^n.factorization 2)*((shifted n S:ℚ)/(powers n S:ℚ))*
      (∏p∈ordinary n S,(1+1/(p:ℚ)))=2 :=
  normalized hn two spec

theorem tail_product (f:ℕ→ℚ) (S:Finset ℕ) (nn:∀p,0≤f p) :
    (∏p∈S,(1+f p))*(1-∑p∈S,f p)≤1 :=
  productBound f S nn

end FermatEleventhAbundance

/-! Only three known ordinary paths can extend beyond the ten-prime core. -/
namespace FermatEleventhBoundary
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatExterior FermatEleventhFront
open FermatEleventhBudget (ok target)
open FermatEleventhPotential (value)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)

def cost (c:ℕ) : ℚ := if c=7933 then target 1120 else target 201
theorem total : (∑c∈front,cost c)=target 1522 := by decide +kernel
theorem nonneg (c:ℕ) : 0≤cost c := by unfold cost; split <;> norm_num [FermatEleventhBudget.target]

theorem residue {n:ℕ} {S:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀u:ℕ,u∈S ↔ u.Prime ∧ u≠2 ∧ u^2∣n) (base:core⊆ordinary n S) :
    ∀p∈ordinary n S\core,p%3=1 := by
  have five:5∈ordinary n S:=base (by decide : 5∈core)
  have three:3∈ordinary n S:=base (by decide : 3∈core)
  have no3:3∉S:=(mem_filter.mp three).2
  obtain ⟨_,_,unique,_,_,_,_,_⟩:=facts
    (fun p (mp:p∈ordinary n S)=>prime mp)
    (fun _ pr dv=>kernel (fun u mu=>((spec u).mp mu).1) pr dv) (balance hn two spec)
  intro p mp
  obtain ⟨pm,out⟩:=mem_sdiff.mp mp
  have p3:p≠3:=fun e=>out (e ▸ (by decide : 3∈core))
  have no:¬3∣p:=fun d=>p3 (((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (prime pm).1).mp d).symm)
  by_contra bad
  have div:3∣p+1:=by omega
  have eq:=unique 3 (by decide) (by decide) no3 p pm 5 five div (by decide)
  exact out (eq ▸ (by decide : 5∈core))

theorem boundary {n:ℕ} {S:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (two:2∣n)
    (spec:∀u:ℕ,u∈S ↔ u.Prime ∧ u≠2 ∧ u^2∣n) (large:∀u∈S,22421<u)
    (base:core⊆ordinary n S) (gap:∀u∈ordinary n S,u≤155383 → u∈core) :
    ∀q∈ordinary n S\core,∀c∈front,c∣q+1 → value ok 2 q≤cost c := by
  intro q mq c mc cd
  obtain ⟨qm,out⟩:=mem_sdiff.mp mq
  have lower:155383<q:=by by_contra! hi; exact out (gap q qm hi)
  by_cases cap:q≤10000000
  · obtain ⟨found,sub,_,fac⟩:=decomposition hn two spec large base
      (fun u mu lo=>gap u mu (by omega)) qm out cap mc cd
    have row:=classify (prime qm).1 (prime qm).2 cap (residue hn two spec base q mq) found sub fac
    have finite : ∀t∈table,∀h∈front,155383<t.2 → h∣t.2+1 →
        (t.2=1015423 ∧ h=7933) ∨ t.2=8662657 := by decide +kernel
    rcases finite _ row c mc lower cd with ⟨rfl,rfl⟩|rfl
    · decide +kernel
    · unfold cost; split <;> decide +kernel
  · have high:(10000000:ℚ)<q:=by exact_mod_cast Nat.lt_of_not_ge cap
    have pos:(0:ℚ)<(q:ℚ)-1:=by linarith only [high]
    have upper : FermatEleventhPotential.tail q≤target 201 := by
      unfold FermatEleventhPotential.tail FermatEleventhBudget.target
      apply (div_le_div_iff₀ pos (by norm_num)).mpr
      norm_num
      linarith only [high]
    apply (FermatEleventhPotential.value_le_tail ok 2 q).trans
    apply upper.trans
    unfold cost; split <;> decide +kernel

end FermatEleventhBoundary

/-! Additive version of the ordinary-prime path partition. The input potential
may use separate bounds for the four small parent coefficients. Each ordinary
core endpoint is charged at most once. -/
namespace FermatEleventhPaths
open Finset EarlierPairArithmetic.FermatBand7933 EarlierPairArithmetic.FermatExterior EarlierPairArithmetic.FermatActualExterior FermatEleventhFront
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_child)

theorem exterior {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2∣n) (spec : ∀u:ℕ,u∈S ↔ u.Prime ∧ u≠2 ∧ u^2∣n)
    (large : ∀u∈S,223≤u) (base : core⊆ordinary n S)
    (gap : ∀u∈ordinary n S,u<223 → u∈core)
    (res : ∀p∈ordinary n S\core,p%3=1)
    (w first : ℕ→ℚ)
    (charge : ∀p∈ordinary n S\core,1/(p:ℚ)≤w p)
    (step : ∀p∈ordinary n S\core,∀q∈ordinary n S\core,p∣q+1 →
      FermatEleventhParent.Shape p q → 1/(p:ℚ)+w q ≤ w p)
    (first_nonneg : ∀c∈front,0≤first c)
    (boundary : ∀q∈ordinary n S\core,∀c∈front,c∣q+1 →
      (∀r∈ordinary n S,r∣q+1 → c≤r) → w q≤first c) :
    ∃M U : Finset ℕ, M⊆ordinary n S\core ∧ U⊆ordinary n S\core ∧
      (∀q∈M,∃j:ℕ,q+1=2^j) ∧
      (∀q∈U,2∣q+1 ∧ oddPart q≠1 ∧ ∀r:ℕ,r.Prime → r≠2 → r∣q+1 → r∈S) ∧
      ∑p∈ordinary n S\core,1/(p:ℚ) ≤ (∑c∈front,first c)+(∑q∈M,w q)+(∑q∈U,w q) := by
  classical
  let P := ordinary n S
  let X := P\core
  obtain ⟨cl,_,unique,_,_,_,_,_⟩ := facts (fun r (mr:r∈P)=>prime mr)
    (fun _ pr dv=>kernel (fun u mu=>((spec u).mp mu).1) pr dv) (balance hn two spec)
  obtain ⟨g,hg⟩ := exists_child S
  let I := X.filter (fun q=>g q∈X)
  let L := X\I
  let A := L.filter (fun q=>g q≠1)
  let T := L\A
  let M := T.filter (fun q=>oddPart q=1)
  let U := T\M
  have xp {q : ℕ} (mq : q∈X) : q∈P := (mem_sdiff.mp mq).1
  have ix {q : ℕ} (mq : q∈I) : q∈X := (mem_filter.mp mq).1
  have down {q : ℕ} (mq : q∈I) : g q∈X := (mem_filter.mp mq).2
  have lx {q : ℕ} (mq : q∈L) : q∈X := (mem_sdiff.mp mq).1
  have al {q : ℕ} (mq : q∈A) : q∈L := (mem_filter.mp mq).1
  have tl {q : ℕ} (mq : q∈T) : q∈L := (mem_sdiff.mp mq).1
  have mt {q : ℕ} (mq : q∈M) : q∈T := (mem_filter.mp mq).1
  have ut {q : ℕ} (mq : q∈U) : q∈T := (mem_sdiff.mp mq).1
  have inject {q v : ℕ} (mq : q∈X) (mv : v∈X) (ne : g q≠1) (eq : g q=g v) : q=v := by
    have gg := (hg q).2.2.1 ne
    exact unique _ gg.1 gg.2.1 gg.2.2 q (xp mq) v (xp mv) (hg q).1 (eq ▸ (hg v).1)
  have gne {q : ℕ} (mq : q∈I) : g q≠1 :=
    fun e=>Nat.not_prime_one (e ▸ (prime (xp (down mq))).1)
  have injI : Set.InjOn g (↑I) := fun _ mq _ mv e => inject (ix mq) (ix mv) (gne mq) e
  have path := ThreeChainTail.transport (S:=X) (T:=I) (filter_subset _ _) g
    (fun _ mq=>down mq) injI (w:=w) (c:=fun p=>1/(p:ℚ)) charge (fun q mq=>by
      have target := down mq
      have current := ix mq
      have shape := FermatEleventhParent.parent hn two spec large base gap
        (xp target) (xp current) (mem_sdiff.mp current).2
        (res _ target) (res _ current) (hg q).1
      linarith only [step _ target q current (hg q).1 shape])
  have frontier_mem {q : ℕ} (mq : q∈A) : g q∈front := by
    obtain ⟨lq,ne⟩ := mem_filter.mp mq
    have gc := (hg q).2.2.1 ne
    have inP := cl _ gc.1 gc.2.1 gc.2.2 q (xp (lx lq)) (hg q).1
    have inC : g q∈core := by
      by_contra no
      exact (mem_sdiff.mp lq).2 (mem_filter.mpr ⟨lx lq,mem_sdiff.mpr ⟨inP,no⟩⟩)
    have exposed : g q∈frontier core := by
      refine mem_filter.mpr ⟨inC,?_⟩
      intro v mv dv
      have eq := unique _ gc.1 gc.2.1 gc.2.2 q (xp (lx lq)) v (base mv) (hg q).1 dv
      exact (mem_sdiff.mp (lx lq)).2 (eq ▸ mv)
    exact core_paths.2 ▸ exposed
  have injA : Set.InjOn g (↑A) := fun _ mq _ mv e =>
    inject (lx (al mq)) (lx (al mv)) (mem_filter.mp mq).2 e
  have incl : A.image g⊆front := by
    intro c m
    obtain ⟨q,mq,rfl⟩ := mem_image.mp m
    exact frontier_mem mq
  have boundary_sum : ∑q∈A,w q ≤ ∑c∈front,first c := by
    calc _ ≤ ∑q∈A,first (g q) := by
           apply sum_le_sum
           intro q mq
           apply boundary q (lx (al mq)) _ (frontier_mem mq) (hg q).1
           intro r mr dvd
           obtain ⟨rp,r2⟩ := prime mr
           exact (hg q).2.2.2 r rp r2 (mem_filter.mp mr).2 dvd
         _ = ∑c∈A.image g,first c := (sum_image (f:=first) injA).symm
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg incl (fun c mc _=>first_nonneg c mc)
  have split1 := sum_sdiff (f:=w) (show A⊆L from filter_subset _ _)
  have split2 := sum_sdiff (f:=w) (show M⊆T from filter_subset _ _)
  change (∑q∈T,w q)+(∑q∈A,w q)=∑q∈L,w q at split1
  change (∑q∈U,w q)+(∑q∈M,w q)=∑q∈T,w q at split2
  change (∑q∈X,1/(q:ℚ)) ≤ ∑q∈L,w q at path
  refine ⟨M,U,fun _ mq=>lx (tl (mt mq)),fun _ mq=>lx (tl (ut mq)),?_,?_,?_⟩
  · intro q mq
    refine ⟨(q+1).factorization 2,?_⟩
    have eq := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    change 2^(q+1).factorization 2 * oddPart q=q+1 at eq
    simpa only [(mem_filter.mp mq).2,mul_one] using eq.symm
  · intro q mq
    have qt := ut mq
    have gone : g q=1 := by
      by_contra no
      exact (mem_sdiff.mp qt).2 (mem_filter.mpr ⟨tl qt,no⟩)
    obtain ⟨pr,ne⟩ := prime (xp (lx (tl qt)))
    exact ⟨(pr.odd_of_ne_two ne).add_one.two_dvd,fun eq=>(mem_sdiff.mp mq).2
      (mem_filter.mpr ⟨qt,eq⟩),(hg q).2.1 gone⟩
  · change (∑q∈X,1/(q:ℚ)) ≤ _
    linarith only [path,split1,split2,boundary_sum]

end FermatEleventhPaths

/-! Assemble the four disjoint classes of path endpoints supplied by the
ordinary-prime partition. -/
namespace FermatEleventhLeaves
open Finset FermatEleventhPotential EarlierPairArithmetic.FermatExterior
open FermatEleventhBudget (height ok target)

theorem leaves {X b y z : ℕ} {M U : Finset ℕ}
    (ne : y≠z) (yp : y.Prime) (zp : z.Prime) (yl : 25000≤y)
    (branch : z=65537 ∨ 167772161≤z) (xmin : 155383<X)
    (pass : FermatEleventhBudget.geometric (height X y)≤target b ∨
      FermatEleventhBudget.narrow (height X y)≤target b)
    (pm : ∀q∈M,q.Prime ∧ X≤q ∧ q%3=1) (pu : ∀q∈U,q.Prime ∧ X≤q ∧ q%3=1)
    (powers : ∀q∈M,∃j:ℕ,q+1=2^j)
    (leaf : ∀q∈U,2∣q+1 ∧ oddPart q≠1 ∧ ∀r:ℕ,r.Prime → r≠2 → r∣q+1 → r∈({y,z}:Finset ℕ)) :
    (∑q∈M,value ok 2 q)+(∑q∈U,value ok 2 q) ≤
      target 2926+target b+(if z=65537 then target 4060 else target 12)+target 30 := by
  classical
  let Y := U.filter (fun q=>oddPart q=y)
  let R := U\Y
  let Z := R.filter (fun q=>oddPart q=z)
  let C := R\Z
  have yu {q : ℕ} (mq : q∈Y) : q∈U := (mem_filter.mp mq).1
  have ru {q : ℕ} (mq : q∈R) : q∈U := (mem_sdiff.mp mq).1
  have zr {q : ℕ} (mq : q∈Z) : q∈R := (mem_filter.mp mq).1
  have cr {q : ℕ} (mq : q∈C) : q∈R := (mem_sdiff.mp mq).1
  have pow {q u : ℕ} (mq : q∈U) (eq : oddPart q=u) : ∃j:ℕ,0<j ∧ q+1=2^j*u := by
    refine ⟨(q+1).factorization 2,
      Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero q) (leaf q mq).1,?_⟩
    rw [←eq]
    exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
  have mBound := FermatEleventhFixedLeaves.mersenne (U:=M)
    (fun q mq=>⟨(pm q mq).1,by have := (pm q mq).2.1; omega,(pm q mq).2.2⟩) powers
  have yBound := FermatEleventhSingleY.linear (U:=Y) pass (by omega : 997<y)
    (fun q mq=>⟨(pu q (yu mq)).1,by have := (pu q (yu mq)).2.1; omega,
      (pu q (yu mq)).2.1,(pu q (yu mq)).2.2⟩)
    (fun q mq=>pow (yu mq) (mem_filter.mp mq).2)
  have zPow (q : ℕ) (mq : q∈Z) : ∃j:ℕ,0<j ∧ q+1=2^j*z :=
    pow (ru (zr mq)) (mem_filter.mp mq).2
  have zBound : (∑q∈Z,value ok 2 q) ≤ if z=65537 then target 4060 else target 12 := by
    split
    · next eq =>
      exact FermatEleventhFixedLeaves.low_z (U:=Z)
        (fun q mq=>⟨(pu q (ru (zr mq))).1,by have := (pu q (ru (zr mq))).2.1; omega,
          (pu q (ru (zr mq))).2.2⟩) (fun q mq=>by simpa only [eq] using zPow q mq)
    · next bad =>
      exact FermatEleventhFixedLeaves.high_z (branch.resolve_left bad)
        (fun q mq=>(pu q (ru (zr mq))).2.2) zPow
  have zl : 25000≤z := by rcases branch with h|h <;> omega
  have other (q : ℕ) (mq : q∈C) : oddPart q∉({y,z}:Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    rintro (h|h)
    · exact (mem_sdiff.mp (cr mq)).2 (mem_filter.mpr ⟨ru (cr mq),h⟩)
    · exact (mem_sdiff.mp mq).2 (mem_filter.mpr ⟨cr mq,h⟩)
  have cBound := FermatEleventhMixed.mixed ne yp zp yl zl C
    (fun q mq=>by have := (pu q (ru (cr mq))).2.1; omega)
    (fun q mq=>leaf q (ru (cr mq))) other (fun q _=>value_le_tail ok 2 q)
  change (∑q∈C,value ok 2 q) ≤ target 30 at cBound
  have splitY := sum_sdiff (f:=value ok 2) (show Y⊆U from filter_subset _ _)
  have splitZ := sum_sdiff (f:=value ok 2) (show Z⊆R from filter_subset _ _)
  change (∑q∈R,value ok 2 q)+(∑q∈Y,value ok 2 q)=∑q∈U,value ok 2 q at splitY
  change (∑q∈C,value ok 2 q)+(∑q∈Z,value ok 2 q)=∑q∈R,value ok 2 q at splitZ
  linarith only [mBound,yBound,zBound,cBound,splitY,splitZ]

end FermatEleventhLeaves
