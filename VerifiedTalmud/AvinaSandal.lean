import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AvinaSandal
open Catalog
set_option autoImplicit false

def permitted (p : Person) (curved : Prop) (count : Nat) :=
  (p = «rav-ashi» ∧ count ≤ 7) ∨
  ((p = «rebbi-abba-b-bizna» ∨ p = «rabbi-yose-b-chanina») ∧ curved)

def attribution9 : List String := ["בעא", "מיניה", "רב", "הונא", "מרב", "אשי", "חמש", "מהו", "א\"ל", "אפילו", "ז'", "מותר", "ט'", "מאי", "א\"ל", "אפילו", "ח'", "אסור"]
def attribution10 : List String := ["בעא", "מיניה", "ההוא", "רצענא", "מרבי", "אמי", "תפרו", "מבפנים", "מהו", "א\"ל", "מותר", "ולא", "ידענא", "מ\"ט"]
def attribution12 : List String := ["בעא", "מיניה", "ר'", "אבא", "בר", "זבדא", "מר'", "אבא", "בר", "אבינא", "עשאו", "כמין", "כלבוס", "מהו", "א\"ל", "מותר", "איתמר", "נמי", "אמר", "רבי", "יוסי", "בר'", "חנינא", "עשאו", "כמין", "כלבוס", "מותר"]
def attribution13 : List String := ["א\"ר", "ששת", "חיפהו", "כולו", "במסמרות", "כדי", "שלא", "תהא", "קרקע", "אוכלתו", "מותר"]
def attribution14 : List String := ["תניא", "כוותיה", "דרב", "ששת", "לא", "יצא", "האיש", "בסנדל", "המסומר", "ולא", "יטייל", "מבית", "לבית", "אפילו", "ממטה", "למטה", "אבל", "מטלטלין", "אותו", "לכסות", "בו", "את", "הכלי", "ולסמוך", "בו", "כרעי", "המטה", "ור'", "אלעזר", "בר'", "שמעון", "אוסר", "נשרו", "רוב", "ממסמרותיו", "ונשתייר", "בו", "ד'", "או", "ה'", "מותר", "ורבי", "מתיר", "עד", "שבע", "חיפהו", "בעור", "מלמטה", "וקבע", "לו", "מסמרות", "מלמעלה", "מותר", "עשאו", "כמין", "כלבוס", "או", "כמין", "טס", "או", "כמין", "יתד", "או", "שחיפהו", "כולו", "במסמרות", "כדי", "שלא", "תהא", "קרקע", "אוכלתו", "מותר"]

def participant (p : Person) : Bool :=
  if p = «rav-huna-who-asks-rav-ashi» then decide ((attribution9.drop 2).take 2 = ["רב", "הונא"]) else
  if p = «rabbi-ammi» then decide ((attribution10.drop 4).take 2 = ["מרבי", "אמי"]) else
  if p = «rebbi-abba-b-zavida» then decide ((attribution12.drop 3).take 3 = ["אבא", "בר", "זבדא"]) else
  if p = «rav-sheshet» then decide ((attribution13.drop 1).take 1 = ["ששת"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((attribution14.drop 28).take 3 = ["אלעזר", "בר'", "שמעון"]) else
  if p = «rabi» then decide ((attribution14.drop 41).take 2 = ["ורבי", "מתיר"]) else
  false

theorem shape (c : Prop) (n : Nat) :
    (participant «rav-huna-who-asks-rav-ashi» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rebbi-abba-b-zavida» = true ∧
     participant «rav-sheshet» = true ∧
     participant «rabbi-elazar-b-shimon» = true ∧
     participant «rabi» = true) ∧
    (permitted «rebbi-abba-b-bizna» c n ∧ ¬permitted «rav-ashi» False n ↔ c ∧ 8 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [permitted,show «rebbi-abba-b-bizna» ≠ «rav-ashi» by decide]
  omega

theorem reports (c : Prop) (n : Nat) :
    (participant «rav-huna-who-asks-rav-ashi» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rebbi-abba-b-zavida» = true ∧
     participant «rav-sheshet» = true ∧
     participant «rabbi-elazar-b-shimon» = true ∧
     participant «rabi» = true) ∧
    (permitted «rebbi-abba-b-bizna» c n ↔ permitted «rabbi-yose-b-chanina» c n) := by
  refine ⟨by decide, ?_⟩
  simp [permitted,show «rebbi-abba-b-bizna» ≠ «rav-ashi» by decide,
    show «rabbi-yose-b-chanina» ≠ «rav-ashi» by decide]

end Talmud.AvinaSandal
