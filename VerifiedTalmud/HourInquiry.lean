import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.HourInquiry
open Catalog
set_option autoImplicit false

def fit (p : Person) (a b : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (a≤b+30 ∧ b≤a+30)

def attribution11 : List String := ["מגדף", "בה", "רבי", "אבהו", "אימא", "לאתויי", "שמנה", "חקירות", "ושמנה", "חקירות", "מי", "איכא", "אלמה", "לא", "והאיכא", "לאתויי", "בכמה", "בשעה", "ותניא", "נמי", "הכי", "היו", "בודקין", "אותו", "בשמנה", "חקירות"]
def attribution12 : List String := ["הניחא", "לאביי", "אליבא", "דר\"מ", "דאמר", "אין", "אדם", "טועה", "ולא", "כלום", "ולהך", "לישנא", "נמי", "דאמר", "אדם", "טועה", "משהו", "שפיר", "אלא", "לאביי", "אליבא", "דר'", "יהודה", "דאמר", "אדם", "טועה", "חצי", "שעה", "ולרבא", "דאמר", "טעו", "אינשי", "טובא", "מאי", "איכא", "למימר"]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution11.drop 0).take 4 = ["מגדף", "בה", "רבי", "אבהו"]) else
  if p = «abaye» then decide ((attribution12.drop 0).take 2 = ["הניחא", "לאביי"]) else
  if p = «rabbi-meir» then decide ((attribution12.drop 2).take 2 = ["אליבא", "דר\"מ"]) else
  if p = «rava» then decide ((attribution12.drop 28).take 2 = ["ולרבא", "דאמר"]) else
  false

theorem sameHour (a b : Nat) (h : a<60) (k : b<60) : (participant «rabbi-abahu» = true ∧
     participant «abaye» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rava» = true) ∧
    (fit «rabbi-yehudah-b-ilai» a 30 ∧ fit «rabbi-yehudah-b-ilai» b 30) := by
  refine ⟨by decide, ?_⟩
  unfold fit at *
  grind

theorem limit (a b t : Nat) (h : fit «rabbi-yehudah-b-ilai» a t) (k : fit «rabbi-yehudah-b-ilai» b t) : (participant «rabbi-abahu» = true ∧
     participant «abaye» = true ∧
     participant «rabbi-meir» = true ∧
     participant «rava» = true) ∧
    (a≤b+60 ∧ b≤a+60) := by
  refine ⟨by decide, ?_⟩
  unfold fit at *
  grind

end Talmud.HourInquiry
