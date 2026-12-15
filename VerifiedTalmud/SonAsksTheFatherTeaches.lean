import VerifiedTalmud.Catalog
/-! 116a:5–6. The first flag says the son understands enough to ask, the second that he asked. If the son lacks understanding, his father teaches him; otherwise the father answers his questions. On other nights we eat leavened bread and matza, two kinds; on this night only matza. -/
namespace Talmud.SonAsksTheFatherTeaches
open Catalog

def paragraph5 : List String := ["מתני׳", "מזגו", "לו", "כוס", "שני", "וכאן", "הבן", "שואל", "אביו", "ואם", "אין", "דעת", "בבן", "אביו", "מלמדו"]
def paragraph6 : List String := ["מה", "נשתנה", "הלילה", "הזה", "מכל", "הלילות", "שבכל", "הלילות", "אנו", "אוכלין", "חמץ", "ומצה", "הלילה", "הזה", "כולו", "מצה", "שבכל", "הלילות", "אנו", "אוכלין", "שאר", "ירקות", "הלילה", "הזה", "מרור", "שבכל", "הלילות", "אנו", "אוכלין", "בשר", "צלי", "שלוק", "ומבושל", "הלילה", "הזה", "כולו", "צלי", "שבכל", "הלילות", "(אין)", "אנו", "(חייבים", "לטבל", "אפילו)", "פעם", "אחת", "הלילה", "הזה", "שתי", "פעמים"]

def words : List String := paragraph5 ++ paragraph6
abbrev fatherInstructs (sonUnderstands asked : Bool) : Bool := !sonUnderstands || asked
abbrev breadKinds (passoverNight : Bool) : Nat := if passoverNight then 1 else 2

theorem textualCase (a : Bool) :
    ((words.drop 9).take 6 = ["ואם", "אין", "דעת", "בבן", "אביו", "מלמדו"]) ∧
    (fatherInstructs false a = true ∧ fatherInstructs true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 27).take 4 = ["הלילה", "הזה", "כולו", "מצה"]) ∧
    (breadKinds true = 1 ∧ breadKinds false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonAsksTheFatherTeaches
