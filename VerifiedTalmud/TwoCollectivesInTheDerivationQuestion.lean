import VerifiedTalmud.Catalog
/-! 52a:22. The first expression names an assembly and the second names sons. Each is indexed by the person following the group term. The explanation is followed by a renewed proposal to derive from that case. The closing verb repeats the learning root of the earlier question. -/
namespace Talmud.TwoCollectivesInTheDerivationQuestion
open Catalog

def words : List String := ["מאן", "דיליף", "מעדת", "קרח", "מאי", "טעמא", "לא", "יליף", "מבני", "אהרן", "ההוא", "שריפה", "ממש", "הואי", "ונילף", "מינה"]

abbrev sources114 := [(words[2]!, «korach»), (words[8]!, «aaron»)]

def inPassage (p : Person) : Bool :=
  if p = «korach» then decide ((words.drop 3).take 1 = ["קרח"]) else
  if p = «aaron» then decide ((words.drop 9).take 1 = ["אהרן"]) else
  false

theorem textualCase  :
    (inPassage «korach» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 0).take 10 = ["מאן", "דיליף", "מעדת", "קרח", "מאי", "טעמא", "לא", "יליף", "מבני", "אהרן"]) ∧
    (sources114.map Prod.fst = ["מעדת","מבני"] ∧ words[3]? = some "קרח" ∧ words[9]? = some "אהרן") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «korach» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 10).take 6 = ["ההוא", "שריפה", "ממש", "הואי", "ונילף", "מינה"]) ∧
    (words[7]!.toList.filter (· != 'י') = (words[14]!.toList.drop 2).filter (· != 'י') ∧ words[15]? = some "מינה") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoCollectivesInTheDerivationQuestion
