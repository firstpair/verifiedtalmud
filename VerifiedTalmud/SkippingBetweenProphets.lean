import VerifiedTalmud.Catalog
/-! 41a:7–8. The flag says whether within the Twelve. Allowed. -/
namespace Talmud.SkippingBetweenProphets
open Catalog

def paragraph7 : List String := ["ואין", "מדלגין", "מנביא", "לנביא", "ובנביא", "של", "שנים", "עשר", "מדלגין", "ובלבד", "שלא", "ידלג", "מסוף", "הספר", "לתחילתו"]
def paragraph8 : List String := ["וגולל", "את", "התורה", "ומניחה", "בחיקו", "כו'", "וכל", "כך", "למה", "שלא", "להוציא", "לעז", "על", "ס\"ת"]

def words : List String := paragraph7 ++ paragraph8
abbrev skip3867 (twelve : Bool) : Bool := twelve

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואין", "מדלגין", "מנביא", "לנביא"]) ∧
    (skip3867 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["ובנביא", "של", "שנים", "עשר", "מדלגין"]) ∧
    (skip3867 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SkippingBetweenProphets
