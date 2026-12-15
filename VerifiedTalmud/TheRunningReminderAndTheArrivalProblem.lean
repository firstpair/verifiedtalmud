import VerifiedTalmud.Catalog
/-! 153b:10–11. In the case of a bundle already on the shoulder, running supplies the conspicuous reminder whose absence raises concern about stopping along the way. The discussion separately considers ordinary entry at home and an unusual final action. Track whether either stated concern remains. -/
namespace Talmud.TheRunningReminderAndTheArrivalProblem
open Catalog

def paragraph10 : List String := ["א\"ר", "אדא", "בר", "אהבה", "היתה", "חבילתו", "מונחת", "לו", "על", "כתיפו", "רץ", "תחתיה", "עד", "שמגיע", "לביתו", "דוקא", "רץ", "אבל", "קלי", "קלי", "לא"]
def paragraph11 : List String := ["מאי", "טעמא", "כיון", "דלית", "ליה", "היכירא", "אתי", "למיעבד", "עקירה", "והנחה", "סוף", "סוף", "כי", "מטא", "לביתיה", "אי", "אפשר", "דלא", "קאי", "פורתא", "וקמעייל", "מרשות", "הרבים", "לרה\"י", "דזריק", "ליה", "כלאחר", "יד"]

def words : List String := paragraph10 ++ paragraph11
abbrev routeConcern (runs : Bool) := !runs
abbrev arrivalConcern (usualEntry : Bool) := usualEntry
abbrev outstanding (runs usualEntry : Bool) := routeConcern runs || arrivalConcern usualEntry

theorem textualCase (r : Bool) :
    ((words.drop 15).take 6 = ["דוקא", "רץ", "אבל", "קלי", "קלי", "לא"] ∧
     (words.drop 23).take 8 = ["כיון", "דלית", "ליה", "היכירא", "אתי", "למיעבד", "עקירה", "והנחה"]) ∧
    (routeConcern r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r u : Bool) :
    ((words.drop 31).take 5 = ["סוף", "סוף", "כי", "מטא", "לביתיה"] ∧
     (words.drop 45).take 4 = ["דזריק", "ליה", "כלאחר", "יד"]) ∧
    (outstanding r u = false ↔ r = true ∧ u = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases u <;> decide

end Talmud.TheRunningReminderAndTheArrivalProblem
