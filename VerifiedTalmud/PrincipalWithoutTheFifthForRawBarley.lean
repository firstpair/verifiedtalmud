import VerifiedTalmud.Catalog
/-! 81a:1. Keep the principal and the computed fifth as separate amounts. The exclusion removes only the supplement. The passage classifies this consumption as harmful rather than statutory eating. The amount saved is exactly the supplement. -/
namespace Talmud.PrincipalWithoutTheFifthForRawBarley
open Catalog

def words : List String := ["שכוסס", "שעורים", "של", "תרומה", "משלם", "את", "הקרן", "ואינו", "משלם", "את", "החומש", "(ויקרא", "כב,", "יד)", "כי", "יאכל", "פרט", "למזיק"]

abbrev barley116 (principal extra : Nat) (eating : Bool) := principal + if eating then extra else 0

theorem textualCase (p f : Nat) :
    ((words.drop 0).take 11 = ["שכוסס", "שעורים", "של", "תרומה", "משלם", "את", "הקרן", "ואינו", "משלם", "את", "החומש"]) ∧
    (barley116 p f false = p) := by
  refine ⟨by decide, ?_⟩
  simp [barley116]

theorem consequence (p f : Nat) :
    ((words.drop 14).take 4 = ["כי", "יאכל", "פרט", "למזיק"]) ∧
    (barley116 p f true - barley116 p f false = f) := by
  refine ⟨by decide, ?_⟩
  simp [barley116]

end Talmud.PrincipalWithoutTheFifthForRawBarley
