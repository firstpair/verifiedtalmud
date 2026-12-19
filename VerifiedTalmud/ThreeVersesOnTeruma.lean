import VerifiedTalmud.Catalog
/-! 75a:2–3. Why? Until complete. -/
namespace Talmud.ThreeVersesOnTeruma
open Catalog

def paragraph2 : List String := ["ותלתא", "קראי", "בתרומה", "למה", "לי", "צריכי", "דאי", "מעד", "אשר", "יטהר", "לא", "הוה", "ידענא", "במאי", "כתב", "רחמנא", "ובא", "השמש", "וטהר"]
def paragraph3 : List String := ["ואי", "כתב", "רחמנא", "ובא", "השמש", "ה\"מ", "דלאו", "בר", "כפרה", "אבל", "דבר", "כפרה", "אימא", "עד", "דמייתי", "כפרה", "כתב", "רחמנא", "עד", "מלאת"]

def words : List String := paragraph2 ++ paragraph3
abbrev verses3935 : Nat := 3

theorem textualCase  :
    ((words.drop 0).take 5 = ["ותלתא", "קראי", "בתרומה", "למה", "לי"]) ∧
    (verses3935 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 4 = ["כתב", "רחמנא", "עד", "מלאת"]) ∧
    (verses3935 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeVersesOnTeruma
