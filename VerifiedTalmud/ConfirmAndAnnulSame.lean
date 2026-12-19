import VerifiedTalmud.Catalog
/-! 76b:1–2. Annul. All day. -/
namespace Talmud.ConfirmAndAnnulSame
open Catalog

def paragraph1 : List String := ["אין", "בעלמא", "דרשי", "ק\"ו", "ושאני", "הכא", "דאמר", "קרא", "(במדבר", "ל,", "יד)", "אישה", "יקימנו", "ואישה", "יפרנו", "את", "שבא", "לכלל", "הקם", "בא", "לכלל", "הפר", "את", "שלא", "בא", "לכלל", "הקם", "לא", "בא", "לכלל", "הפר"]
def paragraph2 : List String := ["מתני׳", "הפרת", "נדרים", "כל", "היום", "יש", "בדבר", "להקל", "ולהחמיר"]

def words : List String := paragraph1 ++ paragraph2
abbrev allDay5369 : Bool := true

theorem textualCase  :
    ((words.drop 15).take 7 = ["את", "שבא", "לכלל", "הקם", "בא", "לכלל", "הפר"]) ∧
    (allDay5369 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 32).take 4 = ["הפרת", "נדרים", "כל", "היום"]) ∧
    (allDay5369 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConfirmAndAnnulSame
