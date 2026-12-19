import VerifiedTalmud.Catalog
/-! 96b:10. Only. Most holy. -/
namespace Talmud.AllMostHolyScoured
open Catalog

def words : List String := ["אחד", "קדשי", "קדשים", "וכו':", "ת\"ר", "חטאת", "אין", "לי", "אלא", "חטאת", "כל", "קדשים", "מנין", "ת\"ל", "(ויקרא", "ו,", "י)", "קדש", "קדשים", "היא"]

abbrev included4758 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 5 = ["חטאת", "אין", "לי", "אלא", "חטאת"]) ∧
    (included4758 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 3 = ["קדש", "קדשים", "היא"]) ∧
    (included4758 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AllMostHolyScoured
