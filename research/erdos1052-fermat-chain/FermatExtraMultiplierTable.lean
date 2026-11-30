import FermatExtraIndexRule

/-! Exact modular certificates for extra factors of the binary multiplier. Each row
records a candidate prime, an index dividing its product with the forced base,
and a forbidden divisor of the indexed power sum. -/
namespace FermatExtraMultiplierTable
open FermatK4MultiplierWindow FermatBinaryPartition FermatExtraIndexRule
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
abbrev Row := ℕ×ℕ×ℕ

private def batch00 : List Row := [
  (193,1551527,11607439193344321),
  (197,197,12998849),
  (199,2469213506129,24652627645191937),
  (211,325676179,2334446851073),
  (223,223,14306238969233153),
  (227,2816640532117,1622384946499393),
  (229,229,14657),
  (233,1873087,250424239553),
  (239,1921321,291794862913),
  (241,241,1125953),
  (251,251,144577),
  (257,257,82241),
  (263,263,1918849),
  (269,269,292673)]
private theorem batch00_ok : batch00.all (fun r=>good r.1 r.2.1 r.2.2)=true:=by decide +kernel

private def batch01 : List Row := [
  (271,271,47557249),
  (277,277,13985264641),
  (281,2258959,3700644705473),
  (283,283,507137),
  (293,3635575664803,3024798953116097),
  (307,307,78593),
  (311,311,159233),
  (313,313,2904641),
  (317,489286013,93942914497),
  (337,2709143,727524097793),
  (347,347,44417),
  (349,349,81757585050950114733953),
  (353,353,67777),
  (359,554112551,4858458847169)]
private theorem batch01_ok : batch01.all (fun r=>good r.1 r.2.1 r.2.2)=true:=by decide +kernel

private def batch02 : List Row := [
  (367,4553775662057,466015186152265153),
  (373,373,214849),
  (379,379,363841),
  (383,383,147073),
  (389,389,1394177),
  (397,3191483,3063823681),
  (401,401,51329),
  (409,3287951,37245908929),
  (419,5198997281749,998207478095809),
  (421,421,80833),
  (431,431,220673),
  (433,5372710794743,1031560472590657),
  (439,439,28097),
  (443,3561277,51510310529)]
private theorem batch02_ok : batch02.all (fun r=>good r.1 r.2.1 r.2.2)=true:=by decide +kernel

private def batch03 : List Row := [
  (449,449,7040321),
  (457,457,438721),
  (461,461,310588609),
  (463,463,29633),
  (467,467,806977),
  (479,479,153281),
  (491,491,1036993),
  (499,4011461,331699687169),
  (503,4043617,1035165953),
  (509,509,97729),
  (521,804157769,566127069377),
  (523,807244747,3099819828481),
  (541,4349099,14195459137),
  (547,547,18510690049)]
private theorem batch03_ok : batch03.all (fun r=>good r.1 r.2.1 r.2.2)=true:=by decide +kernel

private def batch04 : List Row := [
  (563,4525957,185718336783937),
  (569,569,7405266433),
  (571,571,13082753),
  (577,577,36929),
  (587,587,8227393),
  (593,593,376521793),
  (599,599,230017),
  (601,601,384641),
  (607,4879673,1640507025217),
  (613,4927907,1576930241),
  (617,617,77199041),
  (619,619,11884801),
  (631,5072609,66877277057),
  (641,641,697409)]
private theorem batch04_ok : batch04.all (fun r=>good r.1 r.2.1 r.2.2)=true:=by decide +kernel

private def batch05 : List Row := [
  (643,7978413489653,7659276950066881),
  (647,647,11428609),
  (653,5249467,16462328513),
  (659,5297701,125449559681),
  (661,5313779,7821882689),
  (673,5410247,155788798158593),
  (677,677,216641),
  (683,683,62551873),
  (691,691,9861953),
  (701,701,628097),
  (709,709,45377),
  (719,719,5199809),
  (727,5844353,32167318913),
  (751,751,432577)]
private theorem batch05_ok : batch05.all (fun r=>good r.1 r.2.1 r.2.2)=true:=by decide +kernel

private def batch06 : List Row := [
  (757,757,48449),
  (761,6117679,200855636929),
  (769,6181991,7121653633),
  (773,773,21817153),
  (787,787,201473),
  (809,809,103553),
  (811,811,6060557272577),
  (821,6600019,1267203649),
  (823,823,1316801),
  (827,1276465403,12907618155137),
  (829,829,2440577),
  (839,839,213763777),
  (853,6857267,38181262657),
  (857,857,12834433)]
private theorem batch06_ok : batch06.all (fun r=>good r.1 r.2.1 r.2.2)=true:=by decide +kernel

private def batch07 : List Row := [
  (859,6905501,75131850881),
  (863,863,12758593),
  (877,877,308816257),
  (883,10956359426693,314841944485450049),
  (887,887,113537),
  (907,7291373,43398252097),
  (911,7323529,1406117569),
  (919,11403051317249,2189385852911809),
  (929,929,1010753),
  (937,937,1139393),
  (941,1452423149,49823923703297),
  (947,1461684083,9728969256449),
  (953,7661167,10786923137),
  (967,967,14915009)]
private theorem batch07_ok : batch07.all (fun r=>good r.1 r.2.1 r.2.2)=true:=by decide +kernel

private def batch08 : List Row := [
  (971,971,378954113),
  (977,7854103,502662593),
  (983,7902337,555818775233),
  (991,991,153422657),
  (997,997,63809),
  (1009,1009,64577),
  (1013,1013,324161),
  (1019,8191741,70776642241),
  (1021,1021,784129),
  (1031,1591337159,1833220407169),
  (1049,1619119961,1898178524518273),
  (1051,8448989,4325882369),
  (1061,1061,834743873),
  (1063,1063,43268353)]
private theorem batch08_ok : batch08.all (fun r=>good r.1 r.2.1 r.2.2)=true:=by decide +kernel

private def batch09 : List Row := [
  (1069,1069,260117633),
  (1087,8738393,1677771457),
  (1091,1683946499,862180607489),
  (1093,8786627,332917283626177),
  (1097,1693207433,2003457217363457),
  (1103,1702468367,217915950977),
  (1109,13760591850739,1010137526579048513),
  (1123,1123,28562004673),
  (1129,1129,9393281),
  (1151,1151,883969),
  (1163,1163,2679553),
  (1171,1171,3084545153),
  (1181,14653975631851,12192107725700033),
  (1187,1187,284120321)]
private theorem batch09_ok : batch09.all (fun r=>good r.1 r.2.1 r.2.2)=true:=by decide +kernel

private def batch10 : List Row := [
  (1193,14802872928703,74843325527522369),
  (8039,64625521,16544133377)]
private theorem batch10_ok : batch10.all (fun r=>good r.1 r.2.1 r.2.2)=true:=by decide +kernel

def rows : List Row := batch00 ++ batch01 ++ batch02 ++ batch03 ++ batch04 ++ batch05 ++ batch06 ++ batch07 ++ batch08 ++ batch09 ++ batch10
private theorem valid_rows : rows.all (fun r=>good r.1 r.2.1 r.2.2)=true:=by
  simp only [rows,List.all_append,batch00_ok,batch01_ok,batch02_ok,batch03_ok,batch04_ok,batch05_ok,batch06_ok,batch07_ok,batch08_ok,batch09_ok,batch10_ok,Bool.and_self]

theorem excluded {n y m t p:ℕ} (h:Branch n y m) (bad:¬Squarefree (seed n)) (shape:m=FermatExtraIndexRule.base*t)
    (mem:p∈rows.map Prod.fst) : ¬p∣t:=by
  obtain ⟨rfl,_,_⟩:=FermatLastBinaryPeriod.data h bad
  obtain ⟨r,rm,rfl⟩:=List.mem_map.mp mem
  exact extra h shape (List.all_eq_true.mp valid_rows r rm)
end FermatExtraMultiplierTable
#print axioms FermatExtraMultiplierTable.excluded
