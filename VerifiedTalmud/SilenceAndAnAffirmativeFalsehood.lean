import VerifiedTalmud.Catalog
/-! 27b:10. Treat withholding adverse information and making a positive false report as distinct acts in the argument about the maidservant. Only with the first concealment counted does the premise exclude an additional lie. This separates the conditional reasoning from a general guarantee of honesty. -/
namespace Talmud.SilenceAndAnAffirmativeFalsehood
open Catalog

def words : List String := ["השתא", "נמי", "אתיא", "ומשקרא", "תרתי", "לא", "עבדה"]

abbrev suspected172 (silent falseReport : Bool) := !(silent && falseReport)

theorem textualCase (s f : Bool) :
    ((words.drop 0).take 4 = ["השתא", "נמי", "אתיא", "ומשקרא"] ∧
     (words.drop 4).take 3 = ["תרתי", "לא", "עבדה"]) ∧
    (suspected172 s f = false ↔ s = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 4).take 3 = ["תרתי", "לא", "עבדה"]) ∧
    (suspected172 false f = true ∧ (suspected172 true f = true ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SilenceAndAnAffirmativeFalsehood
