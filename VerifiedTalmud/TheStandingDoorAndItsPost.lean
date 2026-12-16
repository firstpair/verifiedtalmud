import VerifiedTalmud.Catalog
/-! 22b:3. The initial reading includes both possibilities. The analogy requires the door to stand in place like the post. Test only the condition of remaining installed. Other requirements are held fixed. -/
namespace Talmud.TheStandingDoorAndItsPost
open Catalog

def words : List String := ["דלת", "שומע", "אני", "בין", "עקורה", "בין", "שאינה", "עקורה", "ת\"ל", "מזוזה", "מה", "מזוזה", "מעומד", "אף", "דלת", "נמי", "מעומד"]

abbrev admitted110 (analogical detached : Bool) := !analogical || !detached

theorem textualCase (d : Bool) :
    ((words.drop 0).take 8 = ["דלת", "שומע", "אני", "בין", "עקורה", "בין", "שאינה", "עקורה"] ∧
     (words.drop 8).take 2 = ["ת\"ל", "מזוזה"]) ∧
    (admitted110 false d ≠ admitted110 true d ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 10).take 7 = ["מה", "מזוזה", "מעומד", "אף", "דלת", "נמי", "מעומד"]) ∧
    ((admitted110 false d && admitted110 true d) = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.TheStandingDoorAndItsPost
