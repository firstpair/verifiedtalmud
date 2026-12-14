import VerifiedTalmud.Catalog
/-! 65a:1. The first flag says wine is usual for women, the second that “my drink” in Hosea means wine. Wine is not allotted to a wife; without the verse meaning wine there is no ground to allot it. The verse lists things a woman longs for, namely ornaments, so it does not show that wine is usual for her; only if both were so would wine be allotted. -/
namespace Talmud.WineIsNotAllottedToAWife
open Catalog

def words : List String := ["אין", "פוסקין", "יינות", "לאשה", "ואם", "תאמר", "(הושע", "ב,", "ז)", "אלכה", "אחרי", "מאהבי", "נותני", "לחמי", "ומימי", "צמרי", "ופשתי", "שמני", "ושקויי", "דברים", "שהאשה", "משתוקקת", "עליהן", "ומאי", "נינהו", "תכשיטין"]

abbrev allotWine (wineUsual drinkMeansWine : Bool) : Bool := wineUsual && drinkMeansWine

theorem textualCase (u : Bool) :
    ((words.drop 0).take 4 = ["אין", "פוסקין", "יינות", "לאשה"]) ∧
    (allotWine u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence  :
    ((words.drop 19).take 7 = ["דברים", "שהאשה", "משתוקקת", "עליהן", "ומאי", "נינהו", "תכשיטין"]) ∧
    (allotWine true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineIsNotAllottedToAWife
