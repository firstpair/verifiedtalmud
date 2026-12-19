import VerifiedTalmud.Catalog
/-! 19a:10. No. Non-sacred. -/
namespace Talmud.JuxtapositionTwice
open Catalog

def words : List String := ["וכי", "דבר", "הלמד", "בהקש", "חוזר", "ומלמד", "בהקש", "מעשר", "דגן", "חולין", "הוא"]

abbrev teaches5168 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 7 = ["וכי", "דבר", "הלמד", "בהקש", "חוזר", "ומלמד", "בהקש"]) ∧
    (teaches5168 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["מעשר", "דגן", "חולין", "הוא"]) ∧
    (teaches5168 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JuxtapositionTwice
