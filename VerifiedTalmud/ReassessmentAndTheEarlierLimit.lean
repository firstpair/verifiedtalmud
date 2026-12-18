import VerifiedTalmud.Catalog
/-! 22b:1. For the case continued from 22a:16 use the exemption upon downward reassessment and retain the initial ceiling otherwise. The second example gives eighteen followed by forty. Generalize only the arithmetic of retaining the original ceiling. -/
namespace Talmud.ReassessmentAndTheEarlierLimit
open Catalog

def words : List String := ["ואמדו", "שאין", "יכול", "לקבל", "ארבעים", "פטור", "אמדוהו", "לקבל", "שמונה", "עשרה", "ומשלקה", "אמדו", "שיכול", "הוא", "לקבל", "ארבעים", "פטור:"]

abbrev outstanding2063 (original revised completed : Nat) := if revised < original then 0 else original - completed

theorem textualCase (r c : Nat) :
    ((words.drop 0).take 6 = ["ואמדו", "שאין", "יכול", "לקבל", "ארבעים", "פטור"]) ∧
    (c < 40 → (outstanding2063 40 r c = 0 ↔ r < 40)) := by
  refine ⟨by decide, ?_⟩
  unfold outstanding2063
  split <;> omega

theorem consequence (a b : Nat) :
    ((words.drop 6).take 4 = ["אמדוהו", "לקבל", "שמונה", "עשרה"] ∧
     (words.drop 16).take 1 = ["פטור:"]) ∧
    (a ≤ b → outstanding2063 a b a = 0) := by
  refine ⟨by decide, ?_⟩
  unfold outstanding2063
  split <;> omega

end Talmud.ReassessmentAndTheEarlierLimit
