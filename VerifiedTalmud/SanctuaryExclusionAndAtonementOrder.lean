import VerifiedTalmud.Catalog
/-! 44a:1–3. Inside denotes the sanctuary rather than the courtyard. The interval lasts through departure. Use integer sequence positions for the four groups without requiring consecutive positions. -/
namespace Talmud.SanctuaryExclusionAndAtonementOrder
open Catalog

def paragraph1 : List String := ["יכול", "אפי'", "בעזרה", "ת\"ל", "באהל", "מועד", "אין", "לי", "אלא", "באהל", "מועד", "שבמדבר", "שילה", "ובית", "עולמים", "מנין", "ת\"ל", "בקודש"]
def paragraph2 : List String := ["אין", "לי", "אלא", "בשעת", "הקטרה", "בשעת", "מתן", "דמים", "מנין", "ת\"ל", "בבואו", "לכפר", "אין", "לי", "אלא", "בכניסתו", "ביציאתו", "מנין", "ת\"ל", "עד", "צאתו"]
def paragraph3 : List String := ["וכפר", "בעדו", "ובעד", "ביתו", "ובעד", "כל", "קהל", "ישראל", "כפרתו", "קודמת", "לכפרת", "ביתו", "כפרת", "ביתו", "קודמת", "לכפרת", "אחיו", "הכהנים", "וכפרת", "אחיו", "הכהנים", "קודמת", "לכפרת", "כל", "קהל", "ישראל"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev withdraw (inside interval incense blood : Bool) := inside && interval && (incense || blood)
abbrev ordered (self household priests community : Nat) := self < household ∧ household < priests ∧ priests < community

theorem textualCase (i t : Bool) :
    ((words.drop 23).take 4 = ["בשעת", "מתן", "דמים", "מנין"] ∧
     (words.drop 28).take 2 = ["בבואו", "לכפר"] ∧
     (words.drop 34).take 5 = ["ביציאתו", "מנין", "ת\"ל", "עד", "צאתו"]) ∧
    (withdraw i t false true = true ↔ i = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases t <;> decide

theorem consequence (a b c d : Nat) :
    ((words.drop 47).take 4 = ["כפרתו", "קודמת", "לכפרת", "ביתו"] ∧
     (words.drop 51).take 6 = ["כפרת", "ביתו", "קודמת", "לכפרת", "אחיו", "הכהנים"] ∧
     (words.drop 57).take 8 = ["וכפרת", "אחיו", "הכהנים", "קודמת", "לכפרת", "כל", "קהל", "ישראל"]) ∧
    (ordered a b c d → a+3 ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold ordered
  omega

end Talmud.SanctuaryExclusionAndAtonementOrder
