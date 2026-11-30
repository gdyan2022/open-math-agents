import BinaryChildSieveSets00
import BinaryChildSieveSets01
import BinaryChildSieveSets02
import BinaryChildSieveSets15
import BinaryChildSieveSets16
import BinaryChildSieveSets26
import BinaryRank56Clash04
import BinaryRank56Clash05
import BinaryRank56Sets02
import BinaryRank56Sets10
import FermatRank58Context
import FermatRank58Tree061

/-! Middle-window certificate for the unitary-perfect branch at period 8039. -/
namespace FermatRank58Midwindow
open Finset FermatFixedBox FermatFixedPoolActual FermatFixedPoolForest
open FermatRank56Midwindow (w forces nonnegative)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1006 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s22 FermatRank56Midwindow.set406) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1007 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1008 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1019 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s53 FermatWindowSuccessorSieve.s620) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1021 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s68 FermatWindowSuccessorSieve.s618) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1023 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s89 FermatWindowSuccessorSieve.s615) : False:=by
  exact upper_fail h c.high (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1024 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s30 FermatWindowSuccessorSieve.s612) : False:=by
  exact lower_fail h c.low nonnegative (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1022 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s30 FermatWindowSuccessorSieve.s615) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n1023 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1024 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1020 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s30 FermatWindowSuccessorSieve.s618) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:16636960663∈X
  · exact n1021 c (admitChoice h (req 16636960663 hp) (FermatRank56Midwindow.kill16636960663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1022 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1018 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s30 FermatWindowSuccessorSieve.s620) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:12644257663∈X
  · exact n1019 c (admitChoice h (req 12644257663 hp) (FermatRank56Midwindow.kill12644257663 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1020 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1025 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set113 FermatWindowSuccessorSieve.s647) : False:=by
  exact c.finish FermatRank56Midwindow.set113 FermatWindowSuccessorSieve.s647 h 12644257663 34 6800638288371883134409528716265326849986053033653973286912 3400319145011396749308027690926910811174124396363127869899 [140057090241,201624156021,378324016943,5640161615132]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1017 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set113 FermatWindowSuccessorSieve.s651) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:5091590143∈X
  · exact n1018 c (admitChoice h (req 5091590143 hp) (FermatRank56Midwindow.kill5091590143 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1025 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1005 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatRank56Midwindow.set113 FermatRank56Midwindow.set406) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:4295032831∈X
  · exact n1006 c (admitChoice h (req 4295032831 hp) (FermatRank56Midwindow.kill4295032831 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1017 c (exclude h req hp (by decide +kernel))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1029 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s55 FermatWindowSuccessorSieve.s1079) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s55 FermatWindowSuccessorSieve.s1079 h 580105995533 32 3828477424712223540898168146494277713120622873364006986650484197921128448 1914238712359411578979071929659011620021537877999951419806396321756765339 [18563391857080,44192771025683119304680850]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1031 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s70 FermatWindowSuccessorSieve.s1078) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s70 FermatWindowSuccessorSieve.s1078 h 48299904711 32 239279839044513971306135509155892357070038929585250436665655262370070528 119639919524734007507249811728951822072564748522179098175893996177945279 [1545596950760,99469901487498640953832]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1033 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s91 FermatWindowSuccessorSieve.s1074) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s91 FermatWindowSuccessorSieve.s1074 h 44239303054 32 513857382365931508121278967432797139936842263043393384210662979336513525957787648 256928691188773456114035294765622460541004273084262599284555653959892636099728453 [1415657697734,77447495471735913354644]
    (by decide) (Or.inr (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1034 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s35 FermatWindowSuccessorSieve.s1069) : False:=by
  exact c.finish FermatWindowSuccessorSieve.s35 FermatWindowSuccessorSieve.s1069 h 34360786951 33 29909979880564246413266938644486544633754866198156304583206907796258816 14954989941490652501229002669638467108849491804834245973081184349662139 [408359706526,618857777892,1371364512078]
    (by decide) (Or.inl (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem n1032 {X:Finset ℕ} (c:Context 595589187386 X) (h:Bounds X FermatWindowSuccessorSieve.s35 FermatWindowSuccessorSieve.s1074) : False:=by
  have req:=forces c.law c.sub
  by_cases hp:17180131327∈X
  · exact n1033 c (admitChoice h (req 17180131327 hp) (FermatRank56Midwindow.kill17180131327 c.law c.sub hp) (by decide +kernel) (by decide +kernel))
  · exact n1034 c (exclude h req hp (by decide +kernel))

end FermatRank58Midwindow
#print axioms FermatRank58Midwindow.n1032
