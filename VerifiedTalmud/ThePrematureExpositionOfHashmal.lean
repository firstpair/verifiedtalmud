import VerifiedTalmud.Catalog
/-! 13a:11. The answer distinguishes the child by timing. A parallel case must involve exposition before readiness. Even for the same activity, readiness removes the stated analogy. This supplies no independent permission. -/
namespace Talmud.ThePrematureExpositionOfHashmal
open Catalog

def words : List String := ["ומי", "דרשינן", "בחשמל", "והא", "ההוא", "ינוקא", "דדרש", "בחשמל", "ונפקא", "נורא", "ואכלתיה", "שאני", "ינוקא", "דלאו", "מטי", "זימניה"]

abbrev analogous79 (expounds ready : Bool) := expounds && !ready

theorem textualCase (r : Bool) :
    ((words.drop 0).take 3 = ["ומי", "דרשינן", "בחשמל"] ∧
     (words.drop 4).take 4 = ["ההוא", "ינוקא", "דדרש", "בחשמל"] ∧
     (words.drop 11).take 5 = ["שאני", "ינוקא", "דלאו", "מטי", "זימניה"]) ∧
    (analogous79 true r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (e : Bool) :
    ((words.drop 11).take 5 = ["שאני", "ינוקא", "דלאו", "מטי", "זימניה"]) ∧
    (analogous79 e true = false ∧ (analogous79 e false = true ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ThePrematureExpositionOfHashmal
