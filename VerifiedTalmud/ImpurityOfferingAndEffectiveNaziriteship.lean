import VerifiedTalmud.Catalog
/-! 4b:1–2. Assume the impurity event. Separate whether naziriteship takes effect from whether the ordinary offering rule applies. Take the affirmation of status as a further premise from the wording, leaving the offering exception. -/
namespace Talmud.ImpurityOfferingAndEffectiveNaziriteship
open Catalog

def paragraph1 : List String := ["ואינו", "מביא", "קרבן", "טומא'"]
def paragraph2 : List String := ["קרבן", "הוא", "דלא", "מייתי", "אבל", "נזירות", "חיילא", "עליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev obligation (status offeringRule : Bool) := status && offeringRule

theorem textualCase (s r : Bool) :
    ((words.drop 0).take 4 = ["ואינו", "מביא", "קרבן", "טומא'"]) ∧
    (obligation s r = false ↔ s = false ∨ r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (s r : Bool) :
    ((words.drop 4).take 8 = ["קרבן", "הוא", "דלא", "מייתי", "אבל", "נזירות", "חיילא", "עליה"]) ∧
    (obligation s r = false ∧ s = true ↔ s = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.ImpurityOfferingAndEffectiveNaziriteship
