import VerifiedTalmud.Catalog
/-! 54a:19. Assume ropes of the two different fibers. The explanation reads intertwining and tying together as the combined act. Compare the conjunctive reading with an alternative disjunction. They differ exactly when only one operation occurs. -/
namespace Talmud.IntertwiningAndTyingTheRopes
open Catalog

def words : List String := ["לעולם", "כלאים", "דחבלים", "והכי", "קאמר", "ובלבד", "שלא", "יכרוך", "ויקשור"]

abbrev connection149 (wrapped tied : Bool) := wrapped && tied

theorem textualCase (w t : Bool) :
    ((words.drop 0).take 3 = ["לעולם", "כלאים", "דחבלים"] ∧
     (words.drop 5).take 4 = ["ובלבד", "שלא", "יכרוך", "ויקשור"]) ∧
    (connection149 w t = true ↔ w = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases t <;> decide

theorem consequence (w t : Bool) :
    ((words.drop 6).take 3 = ["שלא", "יכרוך", "ויקשור"]) ∧
    (connection149 w t ≠ (w || t) ↔ w ≠ t) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases t <;> decide

end Talmud.IntertwiningAndTyingTheRopes
