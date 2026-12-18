import VerifiedTalmud.Catalog
/-! 22b:1–2. Read the first clause with the business discussion ending 22a. The second concerns uncovering one shoulder. Restrict the model to these two acts. Treat both choices as optional for the other relatives under this teaching. The comparison concerns compliance with these clauses alone. -/
namespace Talmud.BusinessAndTheUncoveredShoulder
open Catalog

def paragraph1 : List String := ["ממעט", "על", "אביו", "ועל", "אמו", "ממעט"]
def paragraph2 : List String := ["על", "כל", "המתים", "כולן", "רצה", "חולץ", "רצה", "אינו", "חולץ", "על", "אביו", "ועל", "אמו", "חולץ"]

def words : List String := paragraph1 ++ paragraph2
abbrev duties1530 (parent reduced uncovered : Bool) := !parent || (reduced && uncovered)

theorem textualCase (b u : Bool) :
    ((words.drop 1).take 5 = ["על", "אביו", "ועל", "אמו", "ממעט"] ∧
     (words.drop 15).take 5 = ["על", "אביו", "ועל", "אמו", "חולץ"]) ∧
    (duties1530 true b u = true ↔ b = true ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases u <;> decide

theorem consequence (b u : Bool) :
    ((words.drop 0).take 6 = ["ממעט", "על", "אביו", "ועל", "אמו", "ממעט"] ∧
     (words.drop 10).take 5 = ["רצה", "חולץ", "רצה", "אינו", "חולץ"]) ∧
    (duties1530 false b u ≠ duties1530 true b u ↔ b = false ∨ u = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases u <;> decide

end Talmud.BusinessAndTheUncoveredShoulder
