import VerifiedTalmud.Catalog
/-! 62a:9–10. The flag marks a betrothal made to begin after conversion, emancipation, a death or release by a brother-in-law. The clause is parenthesized in this text. The flags record a recognized pregnancy and the birth of a girl. -/
namespace Talmud.BetrothalOnFutureEvents
open Catalog

def paragraph9 : List String := ["האומר", "לאשה", "הרי", "את", "מקודשת", "לי", "לאחר", "שאתגייר", "או", "לאחר", "שתתגיירי", "לאחר", "שאשתחרר", "או", "לאחר", "שתשתחררי", "לאחר", "שימות", "בעליך", "או", "לאחר", "שתמות", "אחותיך", "לאחר", "שיחלוץ", "ליך", "יבמיך", "אינה", "מקודשת"]
def paragraph10 : List String := ["וכן", "האומר", "לחבירו", "אם", "ילדה", "אשתך", "נקבה", "הרי", "זו", "מקודשת", "לי", "אינה", "מקודשת", "(אם", "היתה", "אשת", "חברו", "מעוברת", "והוכר", "עוברה", "דבריו", "קיימין", "ואם", "ילדה", "נקבה", "מקודשת)"]

def words : List String := paragraph9 ++ paragraph10
abbrev betrothed (awaitsFutureEvent : Bool) := !awaitsFutureEvent
abbrev valid (pregnancyKnown bornFemale : Bool) := pregnancyKnown && bornFemale

theorem textualCase (f : Bool) :
    ((words.drop 16).take 7 = ["לאחר", "שימות", "בעליך", "או", "לאחר", "שתמות", "אחותיך"]) ∧
    (betrothed f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (k b : Bool) :
    ((words.drop 47).take 4 = ["והוכר", "עוברה", "דבריו", "קיימין"]) ∧
    (valid k b = true ↔ k = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases b <;> decide

end Talmud.BetrothalOnFutureEvents
