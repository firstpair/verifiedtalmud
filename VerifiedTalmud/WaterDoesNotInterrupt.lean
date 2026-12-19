import VerifiedTalmud.Catalog
/-! 105a:6. The flag says whether water. No concern. -/
namespace Talmud.WaterDoesNotInterrupt
open Catalog

def words : List String := ["ושתיה", "נמי", "לא", "אמרן", "אלא", "בחמרא", "ושיכרא", "אבל", "מיא", "לית", "לן", "בה"]

abbrev interrupts3831 (water : Bool) : Bool := !water

theorem textualCase  :
    ((words.drop 2).take 5 = ["לא", "אמרן", "אלא", "בחמרא", "ושיכרא"]) ∧
    (interrupts3831 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["אבל", "מיא", "לית", "לן", "בה"]) ∧
    (interrupts3831 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaterDoesNotInterrupt
