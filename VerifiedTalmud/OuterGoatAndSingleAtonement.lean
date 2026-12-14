import VerifiedTalmud.Catalog
/-! 8b:8–9. Value 1 stands for the goat offered outside together with the Day of Atonement. Other patterns are left at 0 and are not classified here. The verse says one atonement, so it cannot also do the work of the outer goat. -/
namespace Talmud.OuterGoatAndSingleAtonement
open Catalog

def paragraph8 : List String := ["אין", "בה", "ידיעה", "בתחלה", "ויש", "בה", "ידיעה", "בסוף", "שעיר", "הנעשה", "בחוץ", "ויוה\"כ", "מכפר", "כו':"]
def paragraph9 : List String := ["מכדי", "איתקושי", "איתקוש", "להדדי", "ונכפר", "פנימי", "אדידיה", "ואדחיצון", "ונפקא", "מינה", "להיכא", "דלא", "עבד", "חיצון", "אמר", "קרא", "(שמות", "ל,", "י)", "אחת", "כפרה", "אחת", "מכפר", "ואינו", "מכפר", "שתי", "כפרות"]

def words : List String := paragraph8 ++ paragraph9
abbrev atoningGoat (awareFirst awareEnd : Bool) : Nat := if !awareFirst && awareEnd then 1 else 0
abbrev innerAtonements : Nat := 1

theorem textualCase (f e : Bool) :
    ((words.drop 8).take 5 = ["שעיר", "הנעשה", "בחוץ", "ויוה\"כ", "מכפר"]) ∧
    (atoningGoat f e = 1 ↔ f = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases e <;> decide

theorem consequence  :
    ((words.drop 35).take 6 = ["אחת", "מכפר", "ואינו", "מכפר", "שתי", "כפרות"]) ∧
    (innerAtonements = 1 ∧ innerAtonements ≠ 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OuterGoatAndSingleAtonement
