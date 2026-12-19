import VerifiedTalmud.Catalog
/-! 20a:10. Six months. Asked. -/
namespace Talmud.GoatSixMonths
open Catalog

def words : List String := ["ואני", "איני", "אומר", "כן", "אלא", "עז", "שטינפה", "בת", "ששה", "יולדת", "תוך", "שנתה", "רחל", "שטינפה", "בת", "שנתה", "יולדת", "בתוך", "שתים", "מאי", "איכא", "בין", "גמריה", "לסבריה"]

abbrev months4186 : Nat := 6

theorem textualCase  :
    ((words.drop 5).take 7 = ["עז", "שטינפה", "בת", "ששה", "יולדת", "תוך", "שנתה"]) ∧
    (months4186 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 5 = ["מאי", "איכא", "בין", "גמריה", "לסבריה"]) ∧
    (months4186 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoatSixMonths
