import VerifiedTalmud.Catalog
/-! 66a:1–3. A generalization and a detail: only what resembles the detail in two respects is included. Generalization, detail and generalization: anything resembling it in one respect is included, so the long-headed locust is included. -/
namespace Talmud.LongHeadedLocustTwoSchools
open Catalog

def paragraph1 : List String := ["במאי", "קמיפלגי", "תנא", "דבי", "רב", "ותנא", "דבי", "רבי", "ישמעאל", "בראשו", "ארוך", "קמיפלגי"]
def paragraph2 : List String := ["תנא", "דבי", "רב", "סבר", "אשר", "לו", "כרעים", "כלל", "ארבה", "סלעם", "חרגול", "חגב", "למינהו", "פרט", "כלל", "ופרט", "אין", "בכלל", "אלא", "מה", "שבפרט", "דמיניה", "אין", "דלאו", "דמיניה", "לא", "ומרבי", "דדמי", "ליה", "משני", "צדדין"]
def paragraph3 : List String := ["תנא", "דבי", "ר'", "ישמעאל", "סבר", "אשר", "לו", "כרעים", "כלל", "ארבה", "סלעם", "חרגול", "חגב", "פרט", "למינהו", "חזר", "וכלל", "כלל", "ופרט", "וכלל", "אי", "אתה", "דן", "אלא", "כעין", "הפרט", "ומרבי", "כל", "דדמי", "ליה", "בחד", "צד"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev requiredSides (schoolOfRav : Bool) : Nat := if schoolOfRav then 2 else 1

theorem textualCase  :
    ((words.drop 38).take 5 = ["ומרבי", "דדמי", "ליה", "משני", "צדדין"]) ∧
    (requiredSides true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 69).take 6 = ["ומרבי", "כל", "דדמי", "ליה", "בחד", "צד"]) ∧
    (requiredSides false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LongHeadedLocustTwoSchools
