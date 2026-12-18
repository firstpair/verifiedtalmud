import VerifiedTalmud.Catalog
/-! 77a:6–7. The flags say whether frequent and whether karet applies. Karet would distinguish it. -/
namespace Talmud.DailyAndPaschalBothNeeded
open Catalog

def paragraph6 : List String := ["וכל", "הני", "למה", "לי", "צריכי", "דאי", "כתב", "רחמנא", "תמיד", "הוה", "אמינא", "תמיד", "שכן", "תדיר", "וכליל", "אבל", "פסח", "לא", "קמ\"ל"]
def paragraph7 : List String := ["ואי", "כתב", "רחמנא", "פסח", "פסח", "שהוא", "ענוש", "כרת", "אבל", "תמיד", "דאין", "ענוש", "כרת", "אימא", "לא", "קמ\"ל"]

def words : List String := paragraph6 ++ paragraph7
abbrev overrides3296 (frequent karet : Bool) : Bool := frequent || karet

theorem textualCase  :
    ((words.drop 9).take 9 = ["הוה", "אמינא", "תמיד", "שכן", "תדיר", "וכליל", "אבל", "פסח", "לא"]) ∧
    (overrides3296 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 11 = ["פסח", "שהוא", "ענוש", "כרת", "אבל", "תמיד", "דאין", "ענוש", "כרת", "אימא", "לא"]) ∧
    (overrides3296 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DailyAndPaschalBothNeeded
