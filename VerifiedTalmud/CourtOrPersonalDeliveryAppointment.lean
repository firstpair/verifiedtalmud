import VerifiedTalmud.Catalog
/-! 24a:10–14. Consider only the two grounds for objecting to receipt by an agent from the husband’s agent. Consent dispels offense but leaves the analogy to a courtyard acquired later. The wife completes her first delivery assignment. In one account she appoints a new courier, in the other the court appoints one after her declaration. She receives in person under both. -/
namespace Talmud.CourtOrPersonalDeliveryAppointment
open Catalog

def paragraph10 : List String := ["הניחא", "למ\"ד", "אשה", "עושה", "שליח", "לקבל", "גיטה", "מיד", "שליח", "בעלה", "אלא", "למ\"ד", "אין", "האשה", "עושה", "שליח", "לקבל", "גיטה", "מיד", "שליח", "בעלה", "מאי", "איכא", "למימר"]
def paragraph11 : List String := ["טעמא", "מאי", "משום", "דאיכא", "בזיון", "דבעל", "והכא", "בעל", "לא", "קפיד"]
def paragraph12 : List String := ["הניחא", "למ\"ד", "משום", "בזיון", "דבעל", "אלא", "למ\"ד", "משום", "חצרה", "הבאה", "לאחר", "מיכן", "מאי", "איכא", "למימר"]
def paragraph13 : List String := ["דאמר", "לה", "הוי", "שליח", "להולכה", "עד", "דמטית", "התם", "וכי", "מטית", "התם", "שוי", "שליח", "להולכה", "וקבלי", "את", "גיטך", "מיניה"]
def paragraph14 : List String := ["ואיבעית", "אימא", "דאמר", "לה", "הוי", "שליח", "להולכה", "עד", "דמטית", "התם", "וכי", "מטית", "התם", "אימר", "קמי", "בי", "דינא", "בפני", "נכתב", "ובפני", "נחתם", "ומשוי", "בי", "דינא", "שליח", "וליתבוה", "ניהליך:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
inductive Route where
  | receiptAgent | newCourier | courtCourier
  deriving DecidableEq
def obstacle (offended laterCourtyard : Bool) (r : Route) :=
  r == .receiptAgent && (offended || laterCourtyard)

theorem textualCase (later : Bool) :
    ((words.drop 2).take 8 = ["אשה", "עושה", "שליח", "לקבל", "גיטה", "מיד", "שליח", "בעלה"] ∧
     (words.drop 26).take 8 = ["משום", "דאיכא", "בזיון", "דבעל", "והכא", "בעל", "לא", "קפיד"] ∧
     (words.drop 39).take 7 = ["אלא", "למ\"ד", "משום", "חצרה", "הבאה", "לאחר", "מיכן"]) ∧
    (obstacle false later .receiptAgent = true ↔ later = true) := by
  refine ⟨by decide, ?_⟩
  cases later <;> decide

theorem consequence (r : Route) :
    ((words.drop 60).take 7 = ["שוי", "שליח", "להולכה", "וקבלי", "את", "גיטך", "מיניה"] ∧
     (words.drop 80).take 12 = ["אימר", "קמי", "בי", "דינא", "בפני", "נכתב", "ובפני", "נחתם", "ומשוי", "בי", "דינא", "שליח"]) ∧
    (obstacle true true r = false ↔ r = .newCourier ∨ r = .courtCourier) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CourtOrPersonalDeliveryAppointment
