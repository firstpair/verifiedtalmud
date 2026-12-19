import VerifiedTalmud.Catalog
/-! 36a:5. Different. Not reckoned. -/
namespace Talmud.PiggulNotReckoned
open Catalog

def words : List String := ["אמרי", "שאני", "גבי", "פיגול", "דאמר", "קרא", "(ויקרא", "ז,", "יח)", "לא", "יחשב", "לו", "מכל", "מקום"]

abbrev reckoned5051 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 3 = ["שאני", "גבי", "פיגול"]) ∧
    (reckoned5051 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["לא", "יחשב", "לו", "מכל", "מקום"]) ∧
    (reckoned5051 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiggulNotReckoned
