import VerifiedTalmud.Catalog
/-! 43a:2–3. The flag marks death from the first stone. If the condemned man dies from one stone, the obligation is fulfilled. Without it one might think no second stone is brought when the first does not kill; the plural teaches to bring another. -/
namespace Talmud.OneStoneOrAnother
open Catalog

def paragraph2 : List String := ["אלא", "מעתה", "(ויקרא", "כד,", "כג)", "וירגמו", "אותו", "אבן", "מאי", "עבדי", "ליה", "ההוא", "מבעי", "ליה", "לכדתניא", "וירגמו", "אותו", "באבן", "אותו", "ולא", "בכסותו", "אבן", "שאם", "מת", "באבן", "אחת", "יצא"]
def paragraph3 : List String := ["ואצטריך", "למיכתב", "אבן", "ואיצטריך", "למיכתב", "אבנים", "דאי", "כתב", "רחמנא", "אבן", "הוה", "אמינא", "היכא", "דלא", "מת", "בחדא", "לא", "ניתי", "אחריתי", "ומיקטליה", "כתב", "רחמנא", "אבנים", "ואי", "כתב", "רחמנא", "אבנים", "הוה", "אמינא", "מעיקרא", "נייתי", "תרתי", "כתב", "רחמנא", "אבן"]

def words : List String := paragraph2 ++ paragraph3
abbrev stonesUsed (diedAtFirst : Bool) : Nat := if diedAtFirst then 1 else 2

theorem textualCase  :
    ((words.drop 22).take 5 = ["שאם", "מת", "באבן", "אחת", "יצא"]) ∧
    (stonesUsed true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 7 = ["היכא", "דלא", "מת", "בחדא", "לא", "ניתי", "אחריתי"]) ∧
    (stonesUsed false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneStoneOrAnother
