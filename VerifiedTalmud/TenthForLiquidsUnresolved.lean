import VerifiedTalmud.Catalog
/-! 88b:5. The question is left open. No: teiku. -/
namespace Talmud.TenthForLiquidsUnresolved
open Catalog

def words : List String := ["אחד", "לעשרה", "בלח", "ואחד", "לעשרים", "ביבש", "וכו':", "איבעיא", "להו", "היכי", "קאמר", "אחד", "מעשרה", "בלח", "לעשרה", "דלח", "ואחד", "מעשרים", "ביבש", "לעשרים", "דיבש", "או", "דלמא", "אחד", "מעשרה", "לעשרה", "דלח", "ולעשרים", "דיבש", "תיקו"]

abbrev resolved3060 : Bool := false

theorem textualCase  :
    ((words.drop 11).take 5 = ["אחד", "מעשרה", "בלח", "לעשרה", "דלח"]) ∧
    (resolved3060 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 1 = ["תיקו"]) ∧
    (resolved3060 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenthForLiquidsUnresolved
