import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 112a:3–4, 112a:5–6, 112a:15. Rav Huna and Rav Ḥisda are not individually assigned. Reading owner as the present holder points to the taker, while reading punishment as a consequence permits loss to the victim to be the reason for it. Assume wages are due and overdue. The worker’s request, available funds and absence of redirection are required here. Rav Sheshet and Rabba separately dispute recovery after redirection. Refine Rav Mari son of Rav Kahana’s laundering case to payment of one ma’a per tread. The wage grows even without measuring an improvement in the cloth, so it need not be a price for the enhanced object. -/
namespace Talmud.WhoseLifeAndWhichWages
open Catalog

def paragraph3 : List String := ["מאן", "דאמר", "נפשו", "של", "גזלן", "דכתיב", "(משלי", "כב,", "כב)", "אל", "תגזל", "דל", "כי", "דל", "הוא", "ואל", "תדכא", "עני", "בשער", "וכתיב", "(משלי", "כב,", "כג)", "כי", "ה'", "יריב", "ריבם", "וקבע", "את", "קבעיהם", "נפש", "ומ\"ד", "נפשו", "של", "נגזל", "דכתיב", "(משלי", "א,", "יט)", "כן", "ארחות", "כל", "בוצע", "בצע", "את", "נפש", "בעליו", "יקח"]
def paragraph4 : List String := ["ואידך", "נמי", "הכתיב", "את", "נפש", "בעליו", "יקח", "בעליו", "דהשתא", "ואידך", "נמי", "הכתיב", "וקבע", "את", "קבעיהם", "נפש", "מה", "טעם", "קאמר", "מה", "טעם", "קבע", "את", "קבעיהם", "משום", "דנטלו", "נפש:"]
def paragraph5 : List String := ["אימתי", "בזמן", "שתבעו", "לא", "תבעו", "אינו", "עובר", "עליו:", "ת\"ר", "לא", "תלין", "פעולת", "שכיר", "יכול", "אפילו", "לא", "תבעו", "ת\"ל", "אתך", "לדעתך"]
def paragraph6 : List String := ["יכול", "אפי'", "אין", "לו", "ת\"ל", "אתך", "שיש", "אתך", "יכול", "אפי'", "המחהו", "אצל", "חנוני", "ואצל", "שולחני", "ת\"ל", "אתך", "ולא", "שהמחהו", "אצל", "חנוני", "ואצל", "שולחני:"]
def paragraph15 : List String := ["לא", "צריכא", "דקא", "אגריה", "מיניה", "לבטושי", "בטשא", "ובטשא", "במעתא:"]
def context112ap2 : List String := ["דבר", "אחר", "ואליו", "הוא", "נושא", "את", "נפשו", "כל", "הכובש", "שכר", "שכיר", "כאילו", "נוטל", "נפשו", "ממנו", "רב", "הונא", "ורב", "חסדא", "חד", "אמר", "נפשו", "של", "גזלן", "וחד", "אמר", "נפשו", "של", "נגזל"]
def context112ap7 : List String := ["המחהו", "אצל", "חנוני", "ואצל", "שולחני", "אינו", "עובר:", "איבעיא", "להו", "חוזר", "או", "אינו", "חוזר", "רב", "ששת", "אמר", "אינו", "חוזר", "ורבה", "אמר", "חוזר"]
def context112ap14 : List String := ["אמר", "רב", "מרי", "בריה", "דרב", "כהנא", "בגרדא", "דסרבלא", "למאי", "יהבה", "ניהליה", "לרכוכי", "היינו", "שבחיה"]
def context112ap13 : List String := ["ואי", "אמרת", "אומן", "קונה", "בשבח", "כלי", "אמאי", "עובר"]
def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph15

def pointsToTaker (currentHolder : Bool) := currentHolder
def violation (asked funds redirected : Bool) := asked && funds && !redirected
def earnings (treads rate : Nat) := treads * rate

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context112ap2.drop 15).take 2 = ["רב", "הונא"]) else
  if p = «rav-chisda» then decide ((context112ap2.drop 17).take 2 = ["ורב", "חסדא"]) else
  if p = «rav-sheshet» then decide ((context112ap7.drop 13).take 3 = ["רב", "ששת", "אמר"]) else
  if p = «rabbah-b-nachmani» then decide ((context112ap7.drop 18).take 2 = ["ורבה", "אמר"]) else
  if p = «rav-mari-b-rav-kahana» then decide ((context112ap14.drop 0).take 6 = ["אמר", "רב", "מרי", "בריה", "דרב", "כהנא"]) else
  false

theorem subject (now : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 2).take 3 = ["נפשו", "של", "גזלן"] ∧
     (words.drop 32).take 3 = ["נפשו", "של", "נגזל"] ∧
     (words.drop 55).take 2 = ["בעליו", "דהשתא"] ∧
     (words.drop 72).take 3 = ["משום", "דנטלו", "נפש:"]) ∧
    (pointsToTaker now ≠ pointsToTaker (!now) ∧ (pointsToTaker now = false ↔ now = false)) := by
  refine ⟨by decide, ?_⟩
  cases now <;> decide

theorem conditions (demand funds sent : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 78).take 5 = ["לא", "תבעו", "אינו", "עובר", "עליו:"] ∧
     (words.drop 100).take 3 = ["אתך", "שיש", "אתך"] ∧
     (words.drop 112).take 6 = ["ולא", "שהמחהו", "אצל", "חנוני", "ואצל", "שולחני:"]) ∧
    (violation demand funds sent = false ↔ demand = false ∨ funds = false ∨ sent = true) := by
  refine ⟨by decide, ?_⟩
  cases demand <;> cases funds <;> cases sent <;> decide

theorem treading (n : Nat) :
    (inPassage «rav-mari-b-rav-kahana» = true ∧
     (context112ap13.drop 2).take 4 = ["אומן", "קונה", "בשבח", "כלי"] ∧
     (words.drop 120).take 7 = ["דקא", "אגריה", "מיניה", "לבטושי", "בטשא", "ובטשא", "במעתא:"]) ∧
    (earnings (n + 1) 1 = earnings n 1 + 1 ∧ earnings n 1 = n) := by
  refine ⟨by decide, ?_⟩
  simp [earnings]

end Talmud.WhoseLifeAndWhichWages
