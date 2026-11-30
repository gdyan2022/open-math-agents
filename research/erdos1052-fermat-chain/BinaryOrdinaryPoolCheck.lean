import BinaryOrdinaryPoolStructure

/-! Bounded computations certify every ordinary prime in a fixed partner
window. The soundness direction requires no primality claims for entries
retained in a pool. -/
namespace FermatOrdinaryPool
open FermatK4MultiplierWindow FermatActualExterior FermatBand7933

structure Window where
  y : ℕ
  B : ℕ
  pool : List ℕ
  odds : List ℕ
  factors : List ℕ
  ti : ℕ
  tz : ℕ
  ty : ℕ

def candidate (w : Window) (v : ℕ) : Bool :=
  let p:=v-1
  decide (p<49468 ∨ w.B<p ∨ p%3≠1 ∨ p=65537 ∨ p=w.y) ||
    w.pool.contains p || w.factors.any (fun d=>decide (1<d ∧ d<p ∧ d∣p))

def valid (w : Window) (d : ℕ) : Bool :=
  (List.range w.ti).all fun i=>i==0 || (List.range w.tz).all fun a=>
    (List.range w.ty).all fun b=>candidate w (2^i*65537^a*w.y^b*d)

def caps (w : Window) : Prop := w.B+1<2^w.ti ∧ w.B+1<65537^w.tz ∧ w.B+1<w.y^w.ty

theorem complete {w : Window} (ne : w.y≠65537) (limits : caps w)
    (prod : products ((w.B+1)/2) ([223,7933,19423]++w.pool)=w.odds)
    (table : ∀d∈w.odds,valid w d=true) {n m : ℕ} (h : Branch n w.y m) :
    ∀p∈FermatBinaryPartition.outside n w.y, p≤w.B → p∈w.pool := by
  obtain ⟨ci,cz,cy⟩:=limits
  have yl:=h.lower
  have big (v : ℕ) (hv : v∈({65537,w.y}:Finset ℕ)) : 25000≤v := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with eq|eq <;> omega
  obtain ⟨_,gap,res⟩:=FermatTwoEven7933.ordinary_data h.perfect h.repeats big h.known h.gap
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro outside cap
    obtain ⟨hp,off⟩:=Finset.mem_sdiff.mp outside
    have lo : 49468 ≤ p := by
      by_contra! small
      exact off (gap p hp small)
    have residue:=res p hp lo
    have pp := (FermatActualExterior.prime hp).1
    have ordOff := (Finset.mem_filter.mp hp).2
    have ny : p≠w.y := fun eq=>ordOff (eq ▸ (by simp))
    have nz : p≠65537 := fun eq=>ordOff (eq ▸ (by simp))
    obtain ⟨i,a,b,d,ip,shape,hit⟩:=decomposition h ne hp off cap w.pool
      (fun q lt mq oq=>ih q lt (Finset.mem_sdiff.mpr ⟨mq,oq⟩) (by omega))
    rw [prod] at hit
    have bound {r t : ℕ} (pos : 0 < r) (dv : r^t∣p+1) {u : ℕ} (uc : w.B+1<r^u) : t<u := by
      by_contra! bad
      have le: r^u≤p+1 := (Nat.pow_le_pow_right pos bad).trans (Nat.le_of_dvd (Nat.succ_pos p) dv)
      omega
    have di : 2^i∣p+1 := by rw [shape]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have dz : 65537^a∣p+1 := by rw [shape]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    have dy : w.y^b∣p+1 := by rw [shape]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have first:=List.all_eq_true.mp (table d hit) i (List.mem_range.mpr (bound (by decide) di ci))
    have later := (Bool.or_eq_true_iff.mp first).resolve_left (by simpa using (Nat.ne_of_gt ip))
    have second:=List.all_eq_true.mp later a (List.mem_range.mpr (bound (by decide) dz cz))
    have final:=List.all_eq_true.mp second b (List.mem_range.mpr (bound (by omega) dy cy))
    rw [←shape] at final
    change ((decide (p<49468 ∨ w.B<p ∨ p%3≠1 ∨ p=65537 ∨ p=w.y) || w.pool.contains p) ||
      w.factors.any (fun d=>decide (1<d ∧ d<p ∧ d∣p)))=true at final
    rcases Bool.or_eq_true_iff.mp final with initial|composite
    · rcases Bool.or_eq_true_iff.mp initial with bad|present
      · rcases of_decide_eq_true bad with a|a|a|a|a <;> omega
      · exact List.contains_iff_mem.mp present
    · obtain ⟨r,_,v⟩:=List.any_eq_true.mp composite
      obtain ⟨rl,rh,rd⟩:=of_decide_eq_true v
      rcases (Nat.dvd_prime pp).mp rd with one|all <;> omega

end FermatOrdinaryPool
#print axioms FermatOrdinaryPool.complete
