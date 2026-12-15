import VerifiedTalmud.Catalog
/-! 52a:1. Compare the stated grounds for concern after a bird’s fall, varying coarseness and bundling independently. Use the same concern predicate for all three surfaces. -/
namespace Talmud.SandStrawAndRoadDust
open Catalog

def words : List String := ["חול", "הדק", "לא", "חיישינן", "חול", "הגס", "חיישינן", "אבק", "דרכים", "חיישינן", "תיבנא", "ועביד", "בזגא", "חיישינן", "לא", "עביד", "בזגא", "לא", "חיישינן"]

inductive Surface where | sand (coarse : Bool) | straw (bundled : Bool) | roadDust
def concern : Surface → Bool
  | .sand coarse => coarse
  | .straw bundled => bundled
  | .roadDust => true

theorem textualCase (c b : Bool) :
    ((words.drop 0).take 7 = ["חול", "הדק", "לא", "חיישינן", "חול", "הגס", "חיישינן"] ∧
     (words.drop 10).take 9 = ["תיבנא", "ועביד", "בזגא", "חיישינן", "לא", "עביד", "בזגא", "לא", "חיישינן"]) ∧
    (concern (.sand c) ≠ concern (.straw b) ↔ c ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

theorem consequence (c b : Bool) :
    ((words.drop 7).take 3 = ["אבק", "דרכים", "חיישינן"] ∧
     (words.drop 10).take 4 = ["תיבנא", "ועביד", "בזגא", "חיישינן"]) ∧
    (concern (.sand c) = concern .roadDust ∧ concern (.straw b) = concern .roadDust ↔ c = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases b <;> decide

end Talmud.SandStrawAndRoadDust
