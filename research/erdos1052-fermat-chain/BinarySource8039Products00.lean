import BinarySource8039Data

/-! Bounded ordinary-prime data at partner 1543489 and cutoff ten to the eighteenth. -/
namespace FermatSource8039Window
open FermatOrdinaryPool
set_option maxRecDepth 20000 in
set_option maxHeartbeats 200000 in
private theorem tail1080 : products ((w.B+1)/2) (inputs.drop 1080)=[1] := rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem tail1077 : products ((w.B+1)/2) (inputs.drop 1077)=[1] := by
  change products ((w.B+1)/2) (974115081497099551 :: 974124398300093233 :: 974130420974502751 :: inputs.drop 1080)=_
  rw [cons,cons,cons,tail1080]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem tail1074 : products ((w.B+1)/2) (inputs.drop 1074)=[1] := by
  change products ((w.B+1)/2) (972548615351834623 :: 972559745303712157 :: 972580150443969877 :: inputs.drop 1077)=_
  rw [cons,cons,cons,tail1077]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem tail1071 : products ((w.B+1)/2) (inputs.drop 1071)=[1] := by
  change products ((w.B+1)/2) (941801181985906687 :: 941816479792835743 :: 972535137599356927 :: inputs.drop 1074)=_
  rw [cons,cons,cons,tail1074]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem tail1068 : products ((w.B+1)/2) (inputs.drop 1068)=[1] := by
  change products ((w.B+1)/2) (874851831565549183 :: 876257684401479493 :: 941779859793889813 :: inputs.drop 1071)=_
  rw [cons,cons,cons,tail1071]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem tail1065 : products ((w.B+1)/2) (inputs.drop 1065)=[1] := by
  change products ((w.B+1)/2) (848567947068088447 :: 874845149500467583 :: 874850155442787871 :: inputs.drop 1068)=_
  rw [cons,cons,cons,tail1068]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem tail1062 : products ((w.B+1)/2) (inputs.drop 1062)=[1] := by
  change products ((w.B+1)/2) (848548456465215433 :: 848552296529707507 :: 848554723473981151 :: inputs.drop 1065)=_
  rw [cons,cons,cons,tail1065]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem tail1059 : products ((w.B+1)/2) (inputs.drop 1059)=[1] := by
  change products ((w.B+1)/2) (848535571117686271 :: 848539340256862207 :: 848539348451639167 :: inputs.drop 1062)=_
  rw [cons,cons,cons,tail1062]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem tail1056 : products ((w.B+1)/2) (inputs.drop 1056)=[1] := by
  change products ((w.B+1)/2) (848533959106914823 :: 848535100369980157 :: 848535281450152063 :: inputs.drop 1059)=_
  rw [cons,cons,cons,tail1059]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem tail1053 : products ((w.B+1)/2) (inputs.drop 1053)=[1] := by
  change products ((w.B+1)/2) (821722961467697017 :: 847181020404137191 :: 847192331526562303 :: inputs.drop 1056)=_
  rw [cons,cons,cons,tail1056]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem tail1050 : products ((w.B+1)/2) (inputs.drop 1050)=[1] := by
  change products ((w.B+1)/2) (821699785394169181 :: 821713283196919807 :: 821714100747763711 :: inputs.drop 1053)=_
  rw [cons,cons,cons,tail1053]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem tail1047 : products ((w.B+1)/2) (inputs.drop 1047)=[1] := by
  change products ((w.B+1)/2) (810137688859470967 :: 810139281092845567 :: 810151644110163967 :: inputs.drop 1050)=_
  rw [cons,cons,cons,tail1050]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem tail1044 : products ((w.B+1)/2) (inputs.drop 1044)=[1] := by
  change products ((w.B+1)/2) (763307262506103361 :: 763307361218381101 :: 763307419171560001 :: inputs.drop 1047)=_
  rw [cons,cons,cons,tail1047]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem tail1041 : products ((w.B+1)/2) (inputs.drop 1041)=[1] := by
  change products ((w.B+1)/2) (715790010145571743 :: 739168124449229533 :: 739168131005191981 :: inputs.drop 1044)=_
  rw [cons,cons,cons,tail1044]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem tail1038 : products ((w.B+1)/2) (inputs.drop 1038)=[1] := by
  change products ((w.B+1)/2) (715778970637088767 :: 715778970640744447 :: 715789305284816863 :: inputs.drop 1041)=_
  rw [cons,cons,cons,tail1041]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem tail1035 : products ((w.B+1)/2) (inputs.drop 1035)=[1] := by
  change products ((w.B+1)/2) (683395475732163967 :: 683396486724952327 :: 705711805952976961 :: inputs.drop 1038)=_
  rw [cons,cons,cons,tail1038]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem tail1032 : products ((w.B+1)/2) (inputs.drop 1032)=[1] := by
  change products ((w.B+1)/2) (683380845249577471 :: 683384267869359487 :: 683387526522246421 :: inputs.drop 1035)=_
  rw [cons,cons,cons,tail1035]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
private theorem tail1029 : products ((w.B+1)/2) (inputs.drop 1029)=[1] := by
  change products ((w.B+1)/2) (661785819866703871 :: 683378890090619167 :: 683380835076276223 :: inputs.drop 1032)=_
  rw [cons,cons,cons,tail1032]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem tail1026 : products ((w.B+1)/2) (inputs.drop 1026)=[1] := by
  change products ((w.B+1)/2) (661770673340698111 :: 661779248091987967 :: 661783295708795671 :: inputs.drop 1029)=_
  rw [cons,cons,cons,tail1029]
  decide +kernel
end FermatSource8039Window
