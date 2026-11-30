import BinaryFixedPool8039LargeComplete
import FermatFixed8039LeastLayer
import BinaryModularPower

/-! In the specified exponent classes the least dyadic layer at the
partner also contains two different ordinary primes. The first new
large-window witness is 1703227 at phase 23 modulo 20034. -/
namespace FermatFixed8039PartnerPhases
open Finset FermatFixed8039Phase FermatFixed8039LeastLayer
open FermatK4MultiplierWindow FermatK4CutoffPrimes FermatActualExterior FermatOddSources
open FermatBinaryPartition FermatBand7933

structure Row where
  q:ℕ
  start:ℕ
  period:ℕ
  deriving DecidableEq

def rows:List Row:=[
  ⟨7,2,2⟩,⟨199,7,30⟩,⟨571,15,36⟩,⟨877,9,18⟩,⟨1069,19,22⟩,
  ⟨853,36,70⟩,⟨853,71,70⟩,⟨163,17,54⟩,⟨997,21,82⟩,⟨1703227,23,20034⟩,
  ⟨63487,29,10578⟩,⟨83401,31,1380⟩,⟨230431,33,3840⟩,⟨258421,35,1044⟩,
  ⟨4188703,47,1260⟩,⟨1139683,53,189946⟩,⟨52249,59,930⟩,⟨51133,61,4260⟩]

def covered (k:ℕ):Prop:=∃row∈rows,row.start≤k ∧ row.period∣k-row.start
private def run (r b e:ℕ):ℕ:=FermatK4RadixPower.run r b 8 e
private def check (row:Row):Bool:=
  let s:=run (row.q-1) 2 row.start
  decide (row.start<16^8 ∧ row.start+row.period<16^8 ∧ s<16^8 ∧
    run (row.q-1) 2 (row.start+row.period)=s ∧ (run row.q y s+3)%row.q=0 ∧
    ¬row.q∣y ∧ row.q≠2 ∧ row.q≠65537 ∧ row.q≠y ∧ row.q≤100000000000000 ∧
    (row.q=7 ∨ (row.q∉core ∧ row.q∉FermatFixedPool8039Large.w.pool)))

private theorem checked:rows.all check=true:=by decide +kernel

private theorem progression {r:Row} (qr:r.q.Prime) (ok:check r=true) {k:ℕ}
    (lo:r.start≤k) (dv:r.period∣k-r.start) : r.q∣y^(2^k)+3:=by
  let s:=run (r.q-1) 2 r.start
  obtain ⟨j0,t0,s0,rep,hit,off,_⟩:r.start<16^8 ∧ r.start+r.period<16^8 ∧ s<16^8 ∧
    run (r.q-1) 2 (r.start+r.period)=s ∧ (run r.q y s+3)%r.q=0 ∧ ¬r.q∣y ∧ _:=of_decide_eq_true ok
  have cast {M b e:ℕ} (lb:e<16^8):(run M b e:ZMod M)=(b:ZMod M)^e:=FermatK4RadixPower.correct M b 8 e lb
  have modeq {M b e:ℕ} (lb:e<16^8):b^e ≡ run M b e [MOD M]:=by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_pow,cast lb]
  have step:2^(r.start+r.period) ≡ 2^r.start [MOD r.q-1]:=by
    have a:=modeq (M:=r.q-1) (b:=2) t0
    rw [rep] at a
    exact a.trans (modeq j0).symm
  have all (i:ℕ):2^(r.start+r.period*i) ≡ 2^r.start [MOD r.q-1]:=by
    induction i with
    | zero => simpa only [Nat.mul_zero,Nat.add_zero] using (Nat.ModEq.refl (2^r.start))
    | succ i ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,pow_add]
      exact (ih.mul_right (2^r.period)).trans (by simpa only [pow_add] using step)
  obtain ⟨i,hi⟩:=dv
  have kk:k=r.start+r.period*i:=by omega
  let _ : Fact r.q.Prime:=⟨qr⟩
  have nz:(y:ZMod r.q)≠0:=fun z=>off ((ZMod.natCast_eq_zero_iff _ _).mp z)
  have mod:2^k≡s [MOD r.q-1]:=by rw [kk]; exact (all i).trans (modeq j0)
  have pow:=(pow_eq_pow_of_modEq mod (ZMod.pow_card_sub_one_eq_one nz))
  have zero:=(ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hit)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,pow] using
    (show (y:ZMod r.q)^s+3=0 by simpa only [Nat.cast_add,Nat.cast_ofNat,cast s0] using zero)

private theorem primes (r:Row) (hr:r∈rows):r.q.Prime:=by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst r
  all_goals norm_num1

theorem first_two {n m:ℕ} (h:Branch n y m) (condition:covered ((n.factorization y).factorization 2)) :
    2 ≤ (first y ((n.factorization y).factorization 2)).primeFactors.card:=by
  obtain ⟨r,rm,lo,dv⟩:=condition
  have qr:=primes r rm
  have ok:=List.all_eq_true.mp checked r rm
  obtain ⟨_,_,_,_,_,_,nt,nz,ny,limit,why⟩ :
      r.start<16^8 ∧ r.start+r.period<16^8 ∧ run (r.q-1) 2 r.start<16^8 ∧
      run (r.q-1) 2 (r.start+r.period)=run (r.q-1) 2 r.start ∧
      (run r.q y (run (r.q-1) 2 r.start)+3)%r.q=0 ∧ ¬r.q∣y ∧ r.q≠2 ∧ r.q≠65537 ∧
      r.q≠y ∧ r.q≤100000000000000 ∧
      (r.q=7 ∨ (r.q∉core ∧ r.q∉FermatFixedPool8039Large.w.pool)):=of_decide_eq_true ok
  apply initial_gain h (by simp) (FermatFixed8039Rows.rows h).1 (by decide)
  refine ⟨r.q,((Nat.coprime_primes qr Nat.prime_two).mpr nt),progression qr ok lo dv,?_⟩
  intro p pm low edge
  rcases why with eq|⟨noCore,noPool⟩
  · exact missing_edge h pm low 7 (by decide) (eq ▸ edge)
  have data:=mem_filter.mp pm
  have pf:=mem_of_mem_erase data.1
  have one:=simple h pf (ne_of_mem_erase data.1) (fun e=>data.2 (by simp [e])) (fun e=>data.2 (by simp [e]))
  have pres:=member h.perfect pf qr nt (by simpa only [shift,one,pow_one,add_comm (1:ℕ)] using edge)
  have outsideR:r.q∈outside n y:=mem_sdiff.mpr ⟨mem_filter.mpr ⟨pres,by simp [nz,ny]⟩,noCore⟩
  exact noPool (FermatFixedPool8039Large.pool h _ outsideR limit)

theorem phase23 {k:ℕ} (lo:23≤k) (phase:k%20034=23) : covered k:=by
  exact ⟨⟨1703227,23,20034⟩,by decide,lo,by change 20034∣k-23; omega⟩

end FermatFixed8039PartnerPhases
#print axioms FermatFixed8039PartnerPhases.first_two
#print axioms FermatFixed8039PartnerPhases.phase23
