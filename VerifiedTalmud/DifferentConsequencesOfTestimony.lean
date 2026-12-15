import VerifiedTalmud.Catalog
/-! 31a:17–19. Contrast the stated initial threshold with the final testimony accepted by the verse. Use listedOnly for testimony confined to the five listed relationships. Track this evidence alone as a ground for forfeiture. -/
namespace Talmud.DifferentConsequencesOfTestimony
open Catalog

def paragraph17 : List String := ["חמותה", "ובת", "חמותה", "וצרתה", "ויבמתה", "ובת", "בעלה", "הרי", "אלו", "נאמנות", "ולא", "לפוסלה", "מכתובתה", "אלא", "שלא", "תשתה"]
def paragraph18 : List String := ["שהיה", "בדין", "ומה", "אם", "עדות", "ראשונה", "שאין", "אוסרתה", "איסור", "עולם", "אינה", "מתקיימת", "בפחות", "משנים", "עדות", "אחרונה", "שאוסרתה", "איסור", "עולם", "אינו", "דין", "שלא", "תתקיים", "בפחות", "משנים"]
def paragraph19 : List String := ["תלמוד", "לומר", "(במדבר", "ה,", "יג)", "ועד", "אין", "בה", "כל", "עדות", "שיש", "בה"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev initial (n : Nat) : Prop := 2 ≤ n
abbrev finalEvidence (n : Nat) : Prop := 1 ≤ n
abbrev forfeiture (n : Nat) (listedOnly : Bool) : Prop := finalEvidence n ∧ listedOnly = false

theorem textualCase (n : Nat) :
    ((words.drop 20).take 10 = ["עדות", "ראשונה", "שאין", "אוסרתה", "איסור", "עולם", "אינה", "מתקיימת", "בפחות", "משנים"] ∧
     (words.drop 46).take 7 = ["ועד", "אין", "בה", "כל", "עדות", "שיש", "בה"]) ∧
    (finalEvidence n ∧ ¬ initial n ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold finalEvidence initial
  omega

theorem consequence (n : Nat) :
    ((words.drop 7).take 9 = ["הרי", "אלו", "נאמנות", "ולא", "לפוסלה", "מכתובתה", "אלא", "שלא", "תשתה"]) ∧
    (finalEvidence n → ¬ forfeiture n true) := by
  refine ⟨by decide, ?_⟩
  simp [forfeiture]

end Talmud.DifferentConsequencesOfTestimony
