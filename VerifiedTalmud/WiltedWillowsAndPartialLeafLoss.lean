import VerifiedTalmud.Catalog
/-! 33b:15. Assume proper ownership and species and no separate disqualification. Compare drying and stripped leaves with the later cases. Wilting falls short of complete drying. Partial leaf loss and growth on rainwater are separately accepted. -/
namespace Talmud.WiltedWillowsAndPartialLeafLoss
open Catalog

def words : List String := ["מתני׳", "ערבה", "גזולה", "ויבשה", "פסולה", "של", "אשרה", "ושל", "עיר", "הנדחת", "פסולה", "נקטם", "ראשה", "נפרצו", "עליה", "והצפצפה", "פסולה", "כמושה", "ושנשרו", "מקצת", "עליה", "ושל", "בעל", "כשרה:"]

inductive Condition where | dry | wilted | stripped | partialLoss | rainFed deriving DecidableEq
open Condition
abbrev fit (c : Condition) := c ≠ dry ∧ c ≠ stripped

theorem textualCase  :
    ((words.drop 1).take 4 = ["ערבה", "גזולה", "ויבשה", "פסולה"] ∧
     (words.drop 13).take 4 = ["נפרצו", "עליה", "והצפצפה", "פסולה"]) ∧
    (¬ fit dry ∧ ¬ fit stripped) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Condition) :
    ((words.drop 17).take 7 = ["כמושה", "ושנשרו", "מקצת", "עליה", "ושל", "בעל", "כשרה:"]) ∧
    (fit c ↔ c = wilted ∨ c = partialLoss ∨ c = rainFed) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WiltedWillowsAndPartialLeafLoss
