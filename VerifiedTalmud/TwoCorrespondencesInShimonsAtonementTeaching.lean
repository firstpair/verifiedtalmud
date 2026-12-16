import VerifiedTalmud.Catalog
import VerifiedTalmud.AtonementForPriestsAndIsraelitesByCategory
/-! 2b:11. Code the inner goat by zero, the sent goat by one and the bull by two. The second coordinate records confession as opposed to blood. Comparing both correspondences gives a single bull for priests and two distinct goats for Israel. -/
namespace Talmud.TwoCorrespondencesInShimonsAtonementTeaching
open Catalog

def words : List String := ["ר\"ש", "אומר", "כשם", "שדם", "השעיר", "הנעשה", "בפנים", "מכפר", "על", "ישראל", "כך", "דם", "הפר", "מכפר", "על", "הכהנים", "כשם", "שוידויו", "של", "שעיר", "המשתלח", "מכפר", "על", "ישראל", "כך", "וידויו", "של", "פר", "מכפר", "על", "הכהנים:"]

abbrev rite104 (priest confession : Bool) := (if priest then 2 else if confession then 1 else 0, confession)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ר\"ש"]) else
  false

abbrev parallelWords := (words.drop 1).take 29

theorem textualCase (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 7 = ["שדם", "השעיר", "הנעשה", "בפנים", "מכפר", "על", "ישראל"] ∧
     (words.drop 10).take 6 = ["כך", "דם", "הפר", "מכפר", "על", "הכהנים"] ∧
     parallelWords = ((Talmud.AtonementForPriestsAndIsraelitesByCategory.paragraph15).drop 2).take 29) ∧
    ((rite104 false c).1 ≠ (rite104 true c).1 ∧ (rite104 false c).2 = (rite104 true c).2) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 8 = ["כשם", "שוידויו", "של", "שעיר", "המשתלח", "מכפר", "על", "ישראל"] ∧
     (words.drop 24).take 7 = ["כך", "וידויו", "של", "פר", "מכפר", "על", "הכהנים:"]) ∧
    ((rite104 p false).1 = (rite104 p true).1 ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwoCorrespondencesInShimonsAtonementTeaching
