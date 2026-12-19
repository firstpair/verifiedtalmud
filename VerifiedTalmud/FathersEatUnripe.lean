import VerifiedTalmud.Catalog
/-! 39a:1. Fathers eat unripe grapes. The righteous is rescued. -/
namespace Talmud.FathersEatUnripe
open Catalog

def words : List String := ["(יחזקאל", "יח,", "ב)", "אבות", "יאכלו", "בוסר", "ושיני", "בנים", "תקהינה", "(ויקרא", "יט,", "לו)", "מאזני", "צדק", "אבני", "צדק", "(משלי", "יא,", "ח)", "צדיק", "מצרה", "נחלץ", "ויבא", "רשע", "תחתיו"]

abbrev verses3660 : Nat := 3

theorem textualCase  :
    ((words.drop 3).take 3 = ["אבות", "יאכלו", "בוסר"]) ∧
    (verses3660 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 3 = ["צדיק", "מצרה", "נחלץ"]) ∧
    (verses3660 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FathersEatUnripe
