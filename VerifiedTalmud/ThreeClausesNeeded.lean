import VerifiedTalmud.Catalog
/-! 68b:4. The flag says whether it improved then spoiled. All forbid. -/
namespace Talmud.ThreeClausesNeeded
open Catalog

def words : List String := ["הני", "תלתא", "בבי", "דקתני", "למה", "לי", "בשלמא", "בבא", "דסיפא", "קמ\"ל", "בפוגם", "מעיקרא", "מחלוקת", "מציעתא", "נמי", "השביח", "ולבסוף", "פגם", "דברי", "הכל", "אסור"]

abbrev forbidden3270 (improvedThenSpoiled : Bool) : Bool := improvedThenSpoiled

theorem textualCase  :
    ((words.drop 0).take 6 = ["הני", "תלתא", "בבי", "דקתני", "למה", "לי"]) ∧
    (forbidden3270 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["השביח", "ולבסוף", "פגם", "דברי", "הכל", "אסור"]) ∧
    (forbidden3270 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeClausesNeeded
