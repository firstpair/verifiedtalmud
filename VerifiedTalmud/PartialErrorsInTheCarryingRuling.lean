import VerifiedTalmud.Catalog
/-! 4a:18–19. Track the court’s asserted rule for direct outward carrying. These are reconstructions of error. Compare only direct movement for the first ruling. In the second, passing and throwing supply the remaining exception. -/
namespace Talmud.PartialErrorsInTheCarryingRuling
open Catalog

def paragraph18 : List String := ["תנן", "יש", "שבת", "בתורה", "אבל", "המוציא", "מרשות", "לרשות", "פטור", "ואמאי", "הוצאה", "הא", "כתיבא", "לא", "תוציאו", "משא", "מבתיכם"]
def paragraph19 : List String := ["[דאמרי", "הוצאה", "הוא", "דאסור", "הכנסה", "מותר", "ואיבעית", "אימא]", "דאמרי", "הוצאה", "והכנסה", "הוא", "דאסירא", "מושיט", "וזורק", "שרי"]

def words : List String := paragraph18 ++ paragraph19
abbrev prohibits (second inward indirect : Bool) := !indirect && (!inward || second)

theorem textualCase (s : Bool) :
    ((words.drop 10).take 7 = ["הוצאה", "הא", "כתיבא", "לא", "תוציאו", "משא", "מבתיכם"] ∧
     (words.drop 18).take 5 = ["הוצאה", "הוא", "דאסור", "הכנסה", "מותר"]) ∧
    (prohibits s false false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    ((words.drop 26).take 7 = ["הוצאה", "והכנסה", "הוא", "דאסירא", "מושיט", "וזורק", "שרי"]) ∧
    ((prohibits false i false ≠ prohibits true i false ↔ i = true) ∧ prohibits true i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.PartialErrorsInTheCarryingRuling
