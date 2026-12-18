import VerifiedTalmud.Catalog
/-! 50b:10. The flag says whether scribes are rare. Where a scribe is rare. -/
namespace Talmud.ScribeNotAvailable
open Catalog

def words : List String := ["מקדשי", "והדר", "כתבי", "פשיטא", "לא", "צריכא", "דלא", "שכיח", "ספרא", "מהו", "דתימא", "ספרא", "הוא", "דאתרמי", "קא", "משמע", "לן"]

abbrev concern2920 (scribeRare : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["מקדשי", "והדר", "כתבי", "פשיטא"]) ∧
    (concern2920 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["לא", "צריכא", "דלא", "שכיח", "ספרא"]) ∧
    (concern2920 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScribeNotAvailable
