import VerifiedTalmud.Catalog
/-! 19b:11. Verbal analogy. Orchard of pomegranates. -/
namespace Talmud.LearnedByAnalogy
open Catalog

def words : List String := ["אלא", "הכי", "קאמר", "להו", "אלפוה", "בג\"ש", "כתיב", "הכא", "(שיר", "השירים", "ד׳:י״ג)", "שלחיך", "פרדס", "רמונים", "וכתיב", "התם", "(איוב", "ה,", "י)", "ושולח", "מים", "על", "פני", "חוצות"]

abbrev analogy4599 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 2 = ["אלפוה", "בג\"ש"]) ∧
    (analogy4599 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 3 = ["שלחיך", "פרדס", "רמונים"]) ∧
    (analogy4599 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LearnedByAnalogy
