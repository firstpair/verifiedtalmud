import VerifiedTalmud.Catalog
/-! 25a:14–15. No: for an animal no verse includes the sac. Flags: a woman, a verse includes the sac. The verse “garments of skin” includes the sac as offspring for a woman. -/
namespace Talmud.ExemptingSacFromWomanNotFromAnimal
open Catalog

def paragraph14 : List String := ["ואילו", "שפיר", "בבהמה", "לא", "פטר", "אי", "אמרת", "בשלמא", "בצלול", "מחלוקת", "משום", "הכי"]
def paragraph15 : List String := ["אשה", "דרבי", "בה", "קרא", "פטר", "בה", "שפיר", "בבהמה", "דלא", "רבי", "קרא", "לא", "פטר", "בה", "שפיר"]

def words : List String := paragraph14 ++ paragraph15
abbrev exempts (isWoman verseIncludes : Bool) : Bool := isWoman && verseIncludes

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואילו", "שפיר", "בבהמה", "לא", "פטר"]) ∧
    (exempts false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 7 = ["אשה", "דרבי", "בה", "קרא", "פטר", "בה", "שפיר"]) ∧
    (exempts true true = true ∧ exempts true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExemptingSacFromWomanNotFromAnimal
