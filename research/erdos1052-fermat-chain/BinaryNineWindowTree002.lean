import BinaryNineWindowBoxes
import BinaryNineWindowTree001
import BinaryRank56Clash05
import BinaryRank56Clash06
import BinaryRank56Sets04
import BinaryRank56Sets05
import BinaryRank56Sets06
import BinaryRank56Sets07
import BinaryRank56Sets11
import BinaryRank56Sets13
import BinaryRank56Sets16
import BinaryRank56Sets18
import BinaryRank56Sets19
import BinaryRank56Sets20
import BinaryRank56Sets21
import BinaryRank56Sets23

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n55 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set161 set757) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:39444906847∈X
  · exact FermatNineWindowBoxes.n56 c (admitChoice h (req 39444906847 hp) (kill39444906847 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n57 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n53 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set161 set759) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact FermatNineWindowBoxes.n54 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n55 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n51 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set161 set761) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:33273350167∈X
  · exact FermatNineWindowBoxes.n52 c (admitChoice h (req 33273350167 hp) (kill33273350167 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n53 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n49 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set161 set763) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact FermatNineWindowBoxes.n50 c (admitChoice h (req 17180131327 hp) (kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n51 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n61 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set239 set812) : covered (X∩oldPool):=by
  exact box h ⟨0,by decide⟩ (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n62 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set222 set935) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n60 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set222 set937) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360131583∈X
  · exact FermatNineWindowBoxes.n61 c (admitChoice h (req 34360131583 hp) (kill34360131583 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n62 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n67 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set291 set535) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n69 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set301 set443) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n70 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set276 set865) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n68 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set276 set866) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:88114671487∈X
  · exact FermatNineWindowBoxes.n69 c (admitChoice h (req 88114671487 hp) (kill88114671487 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n70 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n66 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set276 set868) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:59860992511∈X
  · exact FermatNineWindowBoxes.n67 c (admitChoice h (req 59860992511 hp) (kill59860992511 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n68 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n72 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set286 set663) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n73 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X set260 set856) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
end FermatNineWindowBoxes
