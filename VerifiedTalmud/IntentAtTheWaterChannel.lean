import VerifiedTalmud.Catalog
/-! 19a:6–7. The first component is purity of the hands for ordinary produce. The fruit falls into the water unintentionally. The second component records susceptibility of the fruit to impurity. The passage does not assert actual contamination. -/
namespace Talmud.IntentAtTheWaterChannel
open Catalog

def paragraph6 : List String := ["אלא", "מהא", "דתנן", "פירות", "שנפלו", "לתוך", "אמת", "המים", "ופשט", "מי", "שידיו", "טמאות", "ונטלן", "ידיו", "טהורות", "ופירות", "אינן", "בכי", "יותן"]
def paragraph7 : List String := ["ואם", "בשביל", "שיודחו", "ידיו", "ידיו", "טהורות", "והפירות", "הרי", "הן", "בכי", "יותן"]

def words : List String := paragraph6 ++ paragraph7
abbrev outcome (washing : Bool) := (true,washing)

theorem textualCase (w : Bool) :
    ((words.drop 8).take 11 = ["ופשט", "מי", "שידיו", "טמאות", "ונטלן", "ידיו", "טהורות", "ופירות", "אינן", "בכי", "יותן"]) ∧
    ((outcome w).1 = true ∧ outcome false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 19).take 11 = ["ואם", "בשביל", "שיודחו", "ידיו", "ידיו", "טהורות", "והפירות", "הרי", "הן", "בכי", "יותן"]) ∧
    (outcome a ≠ outcome b ↔ (outcome a).2 ≠ (outcome b).2) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.IntentAtTheWaterChannel
