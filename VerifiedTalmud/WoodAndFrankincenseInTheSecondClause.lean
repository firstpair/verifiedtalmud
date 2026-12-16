import VerifiedTalmud.Catalog
/-! 36b:13. Compare the ordinary food test with the additional sacred status in this argument about susceptibility to impurity. For sacred wood and frankincense, the argument treats sacred status as supplying food status for this purpose. It makes no claim about physical edibility. -/
namespace Talmud.WoodAndFrankincenseInTheSecondClause
open Catalog

def words : List String := ["אלא", "מסיפא", "והבשר", "לרבות", "עצים", "ולבונה", "עצים", "ולבונה", "בני", "אכילה", "נינהו", "אלא", "חבת", "הקדש", "מכשרא", "להו", "ומשויא", "להו", "אוכל", "הכא", "נמי", "חבת", "הקדש", "מכשרתה"]

abbrev treated161 (food sacred : Bool) := food || sacred

theorem textualCase (f s : Bool) :
    ((words.drop 2).take 4 = ["והבשר", "לרבות", "עצים", "ולבונה"] ∧
     (words.drop 6).take 5 = ["עצים", "ולבונה", "בני", "אכילה", "נינהו"]) ∧
    (treated161 f s ≠ f ↔ f = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 12).take 7 = ["חבת", "הקדש", "מכשרא", "להו", "ומשויא", "להו", "אוכל"] ∧
     (words.drop 19).take 5 = ["הכא", "נמי", "חבת", "הקדש", "מכשרתה"]) ∧
    (treated161 false s = s ∧ treated161 false true = treated161 true false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WoodAndFrankincenseInTheSecondClause
