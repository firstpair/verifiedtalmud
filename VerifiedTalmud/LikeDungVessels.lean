import VerifiedTalmud.Catalog
/-! 69b:1. Not susceptible. Not digested. -/
namespace Talmud.LikeDungVessels
open Catalog

def words : List String := ["ככלי", "גללים", "ככלי", "אדמה", "ואין", "מקבלין", "טומאה", "דאמר", "מר", "כלי", "אבנים", "וכלי", "גללים", "וכלי", "אדמה", "אין", "מקבלין", "טומאה", "לא", "מדברי", "תורה", "ולא", "מדברי", "סופרים", "או", "דלמא", "לא", "הוי", "עיכול"]

abbrev impure4116 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 7 = ["ככלי", "גללים", "ככלי", "אדמה", "ואין", "מקבלין", "טומאה"]) ∧
    (impure4116 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["או", "דלמא", "לא", "הוי", "עיכול"]) ∧
    (impure4116 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LikeDungVessels
