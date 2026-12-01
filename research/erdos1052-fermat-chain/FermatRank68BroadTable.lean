import FermatRank68BroadFailures00
import FermatRank68BroadFailures01
import FermatRank68BroadFailures02
import FermatRank68BroadFailures03
import FermatRank68BroadFailures04
import FermatRank68BroadFailures05
import FermatRank68BroadFailures06
import FermatRank68BroadFailures07
import FermatRank68BroadFailures08
import FermatRank68BroadFailures09
import FermatRank68BroadFailures10
import FermatRank68BroadFailures11
import FermatRank68BroadFailures12
import FermatRank68BroadFailures13
import FermatRank68BroadFailures14
import FermatRank68BroadFailures15
import FermatRank68BroadFailures16
import FermatRank68BroadFailures17
import FermatRank68BroadFailures18
import FermatRank68BroadFailures19
import FermatRank68BroadFailures20
import FermatRank68BroadFailures21
import FermatRank68BroadFailures22
import FermatRank68BroadFailures23
import FermatRank68BroadFailures24
import FermatRank68BroadFailures25
import FermatRank68BroadFailures26
import FermatRank68BroadFailures27
import FermatRank68BroadFailures28
import FermatRank68BroadFailures29
import FermatRank68BroadFailures30
import FermatRank68BroadFailures31

/-! The assembled finite table of excluded successors. -/
namespace FermatRank68BroadFailures
open FermatOrdinaryRejectTree FermatRankBroadCoverage
def table : Tree := (.node 163716235829257265610751 (.node 189227042974013063167 (.node 4023758498178124093 (.node 251079507955384321 (.node 37205593362006007 part0 part1) (.node 1152932499697958911 part2 part3)) (.node 32138667711835111423 (.node 10934440261237213183 part4 part5) (.node 76197927201299529727 part6 part7))) (.node 6951255922300506079231 (.node 1180598356170760258111 (.node 514210837169622253567 part8 part9) (.node 2799125944679612284927 part10 part11)) (.node 31869992643510732556561 (.node 13902723980096150953981 part12 part13) (.node 73170126765209145264127 part14 part15)))) (.node 235222222235325023249235967 (.node 5073228346024993866481663 (.node 918836805606738372067327 (.node 387532517668193352808711 part16 part17) (.node 2109648533047095616276807 part18 part19)) (.node 33753850552409993624158207 (.node 14236172128870886694452191 part20 part21) (.node 83823991777672136065092607 part22 part23))) (.node 28235183109687180479104699423 (.node 2156756570054070060319506433 (.node 710608798820808435367003831 part24 part25) (.node 7288904456586251589688229887 part26 part27)) (.node 553014828261208140069390516223 (.node 126345689347049852179066118143 part28 part29) (.node 2746672092527517883815847559167 part30 part31)))))
theorem valid : audit table=true := (audit_node (by decide +kernel) (audit_node (by decide +kernel) (audit_node (by decide +kernel) (audit_node (by decide +kernel) (audit_node (by decide +kernel) good0 good1) (audit_node (by decide +kernel) good2 good3)) (audit_node (by decide +kernel) (audit_node (by decide +kernel) good4 good5) (audit_node (by decide +kernel) good6 good7))) (audit_node (by decide +kernel) (audit_node (by decide +kernel) (audit_node (by decide +kernel) good8 good9) (audit_node (by decide +kernel) good10 good11)) (audit_node (by decide +kernel) (audit_node (by decide +kernel) good12 good13) (audit_node (by decide +kernel) good14 good15)))) (audit_node (by decide +kernel) (audit_node (by decide +kernel) (audit_node (by decide +kernel) (audit_node (by decide +kernel) good16 good17) (audit_node (by decide +kernel) good18 good19)) (audit_node (by decide +kernel) (audit_node (by decide +kernel) good20 good21) (audit_node (by decide +kernel) good22 good23))) (audit_node (by decide +kernel) (audit_node (by decide +kernel) (audit_node (by decide +kernel) good24 good25) (audit_node (by decide +kernel) good26 good27)) (audit_node (by decide +kernel) (audit_node (by decide +kernel) good28 good29) (audit_node (by decide +kernel) good30 good31)))))
theorem rejects {p:ℕ} : table.has p=true → fails p=true := miss valid
end FermatRank68BroadFailures
#print axioms FermatRank68BroadFailures.rejects
