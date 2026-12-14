import VerifiedTalmud.Catalog
/-! 5b:8–9. Only once the accused has been killed; the second flag marks that killing. After the verdict while the intended victim is still alive, as “his brother” in the verse is alive. -/
namespace Talmud.ConspiringWitnessesAfterTheVerdict
open Catalog

def paragraph8 : List String := ["מתני׳", "אין", "העדים", "זוממין", "נהרגין", "עד", "שיגמר", "הדין", "שהרי", "הצדוקין", "אומרים", "עד", "שיהרג", "שנאמר", "(שמות", "כא,", "כג)", "נפש", "תחת", "נפש"]
def paragraph9 : List String := ["אמרו", "להם", "חכמים", "והלא", "כבר", "נאמר", "(דברים", "יט,", "יט)", "ועשיתם", "לו", "כאשר", "זמם", "לעשות", "לאחיו", "והרי", "אחיו", "קיים", "ואם", "כן", "למה", "נאמר", "נפש", "תחת", "נפש", "יכול", "משעה", "שקבלו", "עדותן", "יהרגו", "תלמוד", "לומר", "נפש", "תחת", "נפש", "הא", "אינן", "נהרגין", "עד", "שיגמר", "הדין:"]

def words : List String := paragraph8 ++ paragraph9
abbrev executedSadducees (verdict victimKilled : Bool) := victimKilled
abbrev executedSages (verdict victimAlive : Bool) := verdict && victimAlive

theorem textualCase (v : Bool) :
    ((words.drop 8).take 5 = ["שהרי", "הצדוקין", "אומרים", "עד", "שיהרג"]) ∧
    (executedSadducees v false = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a : Bool) :
    ((words.drop 35).take 3 = ["והרי", "אחיו", "קיים"]) ∧
    (executedSages true a = a ∧ executedSages false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ConspiringWitnessesAfterTheVerdict
