import BinaryNineWindowBoxes
import BinaryNineWindowClash00
import BinaryNineWindowSets01
import BinaryNineWindowSets02
import BinaryNineWindowSets04
import BinaryRank56Clash05
import BinaryRank56Clash07
import BinaryRank56Clash08

/-! Nine covering intervals for the small ordinary-prime selection. -/
namespace FermatNineWindowBoxes
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest FermatRank56Midwindow
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n530 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra85 extra177) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n531 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra52 extra173) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n529 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra52 extra177) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:34360786951∈X
  · exact FermatNineWindowBoxes.n530 c (admitChoice h (req 34360786951 hp) (kill34360786951 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n531 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n536 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra103 extra183) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n538 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra104 extra182) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n540 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra105 extra181) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n542 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra106 extra180) : covered (X∩oldPool):=by
  exact False.elim (upper_fail h c.high (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n543 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra102 extra107) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n541 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra102 extra180) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:10427695949023∈X
  · exact FermatNineWindowBoxes.n542 c (admitChoice h (req 10427695949023 hp) (kill10427695949023 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n543 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n539 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra102 extra181) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:4764716586241∈X
  · exact FermatNineWindowBoxes.n540 c (admitChoice h (req 4764716586241 hp) (kill4764716586241 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n541 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n537 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra102 extra182) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:4398180729727∈X
  · exact FermatNineWindowBoxes.n538 c (admitChoice h (req 4398180729727 hp) (kill4398180729727 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n539 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n535 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra102 extra183) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:4398113619967∈X
  · exact FermatNineWindowBoxes.n536 c (admitChoice h (req 4398113619967 hp) (kill4398113619967 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n537 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n544 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra99 extra184) : covered (X∩oldPool):=by
  exact False.elim (lower_fail h c.low nonnegative (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n534 {X:Finset ℕ} {J:ℕ} (c:Context J X) (h:Bounds X extra99 extra185) : covered (X∩oldPool):=by
  have req:=forces c.law c.sub
  by_cases hp:404616347647∈X
  · exact FermatNineWindowBoxes.n535 c (admitChoice h (req 404616347647 hp) (kill404616347647 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact FermatNineWindowBoxes.n544 c (exclude h req hp (by decide +kernel))
end FermatNineWindowBoxes
