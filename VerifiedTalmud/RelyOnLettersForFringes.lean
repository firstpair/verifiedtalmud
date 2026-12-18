import VerifiedTalmud.Catalog
/-! 40b:1. The flag says whether karet is at stake. All the more so. -/
namespace Talmud.RelyOnLettersForFringes
open Catalog

def words : List String := ["חמץ", "בפסח", "ויוה\"כ", "דכרת", "סמכינן", "אדיסקי", "הכא", "דעשה", "בעלמא", "לא", "כל", "שכן"]

abbrev rely3096 (karet : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["חמץ", "בפסח", "ויוה\"כ", "דכרת", "סמכינן", "אדיסקי"]) ∧
    (rely3096 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["הכא", "דעשה", "בעלמא", "לא", "כל", "שכן"]) ∧
    (rely3096 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RelyOnLettersForFringes
