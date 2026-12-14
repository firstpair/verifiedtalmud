import VerifiedTalmud.Catalog
/-! 52a:9–10. Values are counted in quarter shekels: a sela is eight, a shekel four, a dinar two. A sela stays usable down to a shekel and a dinar down to a quarter shekel, that is, down to half its value. The Master’s question treats them as different measures; on the quarter-shekel reading both stop at half the coin’s value, which the model checks for any loss beyond that. -/
namespace Talmud.ErodedSelaAndDinarStillUsable
open Catalog

def paragraph9 : List String := ["עד", "כמה", "תיפחת", "ויהא", "רשאי", "לקיימה", "בסלע", "עד", "שקל", "בדינר", "עד", "רובע", "פחות", "מכן", "איסר", "אסור", "(להוציאה)", "הרי", "זה", "לא", "ימכרנה", "לא", "לתגר", "ולא", "לחרם", "ולא", "להרג", "מפני", "שמרמין", "בה", "את", "אחרים", "אלא", "יקבנה", "ויתלנה", "בצואר", "בנו", "או", "בצואר", "בתו"]
def paragraph10 : List String := ["אמר", "מר", "בסלע", "עד", "שקל", "בדינר", "עד", "רובע", "מאי", "שנא", "בסלע", "עד", "שקל", "ומאי", "שנא", "בדינר", "עד", "רובע"]

def words : List String := paragraph9 ++ paragraph10
abbrev usable (value original : Nat) : Prop := original ≤ 2 * value

theorem textualCase (v : Nat) :
    ((words.drop 6).take 6 = ["בסלע", "עד", "שקל", "בדינר", "עד", "רובע"]) ∧
    (usable 4 8 ∧ usable 1 2 ∧ (usable v 8 → 4 ≤ v)) := by
  refine ⟨by decide, ?_⟩
  unfold usable
  omega

theorem consequence (n : Nat) :
    ((words.drop 48).take 10 = ["מאי", "שנא", "בסלע", "עד", "שקל", "ומאי", "שנא", "בדינר", "עד", "רובע"]) ∧
    (usable (n + 4) 8 ∧ usable (n + 1) 2) := by
  refine ⟨by decide, ?_⟩
  unfold usable
  omega

end Talmud.ErodedSelaAndDinarStillUsable
