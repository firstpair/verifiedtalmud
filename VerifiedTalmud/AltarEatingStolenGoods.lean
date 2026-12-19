import VerifiedTalmud.Catalog
/-! 55b:1. The flag says whether known. The altar eats stolen goods. -/
namespace Talmud.AltarEatingStolenGoods
open Catalog

def words : List String := ["ומה", "טעם", "אמרו", "נודעה", "אינה", "מכפרת", "שלא", "יאמרו", "מזבח", "אוכל", "גזילות"]

abbrev atones3870 (known : Bool) : Bool := !known

theorem textualCase  :
    ((words.drop 0).take 6 = ["ומה", "טעם", "אמרו", "נודעה", "אינה", "מכפרת"]) ∧
    (atones3870 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 5 = ["שלא", "יאמרו", "מזבח", "אוכל", "גזילות"]) ∧
    (atones3870 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AltarEatingStolenGoods
