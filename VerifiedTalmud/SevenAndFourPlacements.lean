import VerifiedTalmud.Catalog
/-! 40a:2. Add the seven sprinklings to the four applications on the inner altar. An application is indispensable when it is written and then repeated. The Gemara observes that both sets meet both conditions. -/
namespace Talmud.SevenAndFourPlacements
open Catalog

def words : List String := ["מתן", "ארבע", "מנין", "ת\"ל", "כן", "יעשה", "מ\"ש", "מתן", "ז'", "דכתיבן", "וכפילן", "מתן", "ד'", "נמי", "כתיבן", "וכפילן"]

abbrev indispensable (written repeated : Bool) := written && repeated

theorem textualCase (s f : Nat) :
    ((words.drop 0).take 3 = ["מתן", "ארבע", "מנין"]) ∧
    (s = 7 → f = 4 → s + f = 11) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (w r : Bool) :
    ((words.drop 13).take 3 = ["נמי", "כתיבן", "וכפילן"]) ∧
    (indispensable w r = true ↔ (w = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases r <;> decide

end Talmud.SevenAndFourPlacements
