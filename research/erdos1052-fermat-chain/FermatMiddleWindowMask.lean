import FermatNextOrdinaryShape
import BinarySource8039Complete

/-! A fixed integer certifies that a list contains every actual ordinary
prime in a bounded window. The shift of the least missing prime can
only use smaller ordinary factors, all of which occur once. Known
ordinary suppliers exclude all their already used factors. -/
namespace FermatMiddleWindowMask
open Finset FermatK4MultiplierWindow FermatBinaryPartition
open EarlierPairArithmetic.FermatActualExterior EarlierPairArithmetic.FermatBand7933
open FermatOrdinaryPool (products)
open FermatNextOrdinaryShape (unspent)

def mask (Y P:List ℕ) : ℕ :=
  2^60*65537^4*1543489^3*(([223,7933,19423]++P).filter (unspent Y)).prod

private theorem divides_list {cap d:ℕ} (L:List ℕ) (mem:d∈products cap L) : d∣L.prod := by
  induction L generalizing d with
  | nil =>
    have eq : d=1 := by simpa [products] using mem
    simp [eq]
  | cons r L ih =>
    change d∈products cap L ++ (((products cap L).map (r*·)).filter (·≤cap)) at mem
    rw [List.prod_cons]
    rcases List.mem_append.mp mem with old|new
    · exact dvd_mul_of_dvd_right (ih old) r
    · obtain ⟨t,tm,eq⟩:=List.mem_map.mp (List.mem_filter.mp new).1
      rw [←eq]
      exact Nat.mul_dvd_mul_left r (ih tm)

private theorem power_cut {a e k h:ℕ} (pos:0<a) (hp:0<h) (cap:h<a^(k+1))
    (dv:a^e∣h) : a^e∣a^k := by
  apply pow_dvd_pow
  by_contra! no
  have le:=Nat.pow_le_pow_right pos (show k+1≤e by omega)
  exact (not_lt_of_ge (le.trans (Nat.le_of_dvd hp dv))) cap

theorem covered {n m B:ℕ} (h:Branch n 1543489 m) (Y P:List ℕ)
    (know:∀p∈Y,p∈outside n 1543489) (sub:∀p∈Y,p∈P)
    (init:∀p∈outside n 1543489,p≤B → p∈P)
    (keep:∀p∈FermatSource8039Window.w.pool,B<p → p+1∣mask Y P → p∈P) :
    ∀p∈outside n 1543489,p≤1000000000000000000 → p∈P := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro om cap
    by_cases small:p≤B
    · exact init p om small
    by_contra miss
    let A:=P.filter fun r=>decide (r∈outside n 1543489)
    let F:=Y++A
    have onA {r:ℕ} (hit:r∈A) : r∈outside n 1543489 :=
      of_decide_eq_true (List.mem_filter.mp hit).2
    have inF : ∀r∈F,r∈ordinary n {65537,1543489} := by
      intro r hr
      rcases List.mem_append.mp hr with old|add
      · exact (mem_sdiff.mp (know r old)).1
      · exact (mem_sdiff.mp (onA add)).1
    have fresh : p∉F := by
      intro pm
      rcases List.mem_append.mp pm with old|add
      · exact miss (sub p old)
      · exact miss (List.mem_filter.mp add).1
    obtain ⟨i,j,k,d,_,eq,ds⟩:=FermatNextOrdinaryShape.shape h (by decide) om cap F A inF fresh
      (fun r hr=>List.mem_append_right _ hr) (by
        intro r rp ro rc
        have out: r∈outside n 1543489:=mem_sdiff.mpr ⟨ro,rc⟩
        exact List.mem_filter.mpr ⟨ih r rp out (by omega),decide_eq_true out⟩)
    let T:=(([223,7933,19423]++A).filter (unspent F))
    have smaller : T.Sublist ([223,7933,19423]++P) :=
      List.filter_sublist.trans (List.filter_sublist.append_left _)
    have imm : T.filter (unspent Y)=T := by
      apply List.filter_eq_self.mpr
      intro r hr
      apply List.all_eq_true.mpr
      have ok:=List.all_eq_true.mp (List.mem_filter.mp hr).2
      exact fun q qm=>ok q (List.mem_append_left _ qm)
    have only := smaller.filter (unspent Y)
    rw [imm] at only
    have divd := (divides_list T ds).trans only.prod_dvd_prod
    have d2 : 2^i∣p+1 := eq ▸ dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have dz : 65537^j∣p+1 := eq ▸ dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    have dy : 1543489^k∣p+1 := eq ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have cm {v:ℕ} (lt:1000000000000000001<v) : p+1<v:=by omega
    have a:=power_cut (a:=2) (e:=i) (k:=60) (by decide) (Nat.succ_pos p) (cm (by decide)) d2
    have b:=power_cut (a:=65537) (e:=j) (k:=4) (by decide) (Nat.succ_pos p) (cm (by decide)) dz
    have c:=power_cut (a:=1543489) (e:=k) (k:=3) (by decide) (Nat.succ_pos p) (cm (by decide)) dy
    apply miss (keep p (FermatSource8039Window.complete h p om cap) (by omega) ?_)
    rw [eq]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul a b) c) divd

end FermatMiddleWindowMask
#print axioms FermatMiddleWindowMask.covered
