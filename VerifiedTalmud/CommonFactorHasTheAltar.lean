import VerifiedTalmud.Catalog
/-! 19a:7. The flag says whether they involve the altar. They involve the altar. -/
namespace Talmud.CommonFactorHasTheAltar
open Catalog

def words : List String := ["וליהדר", "דינא", "ותיתי", "במה", "הצד", "משום", "דאיכא", "למיפרך", "מה", "להצד", "השוה", "שבהן", "שכן", "יש", "בהן", "צד", "מזבח"]

abbrev refuted3356 (altar : Bool) : Bool := altar

theorem textualCase  :
    ((words.drop 0).take 5 = ["וליהדר", "דינא", "ותיתי", "במה", "הצד"]) ∧
    (refuted3356 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 5 = ["שכן", "יש", "בהן", "צד", "מזבח"]) ∧
    (refuted3356 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CommonFactorHasTheAltar
