import VerifiedTalmud.Catalog
/-! 4a:12–13, 4a:14, 4a:15–16, 4a:17–18. Rav Naḥman’s exchange and the example of the school of Rabbi Yishmael frame the objection. Treat the received comparison as authorizing the surplus-to-gift application. Word resemblance alone need not select its scope. Compare an unrestricted transfer with one limited by the sin-offering verse. The two agree inside the retained scope and differ beyond it only if a transfer was available. Use the separate identifying pronoun in both cases as a marker at the relevant stage. Under this local explanation the pronoun changes the result only for a wrong designation. For the late marker the burning stage can be omitted without invalidation. Rav Huna’s report of Rav in the continuation instead connects the word with retaining status before assignment to pasture. -/
namespace Talmud.HowFarTheSharedWordCarries
open Catalog

def paragraph12 : List String := ["ועוד", "ליגמר", "עונו", "עונו", "מעון", "דשמיעת", "הקול", "דכתיב", "(ויקרא", "ה,", "א)", "אם", "לא", "יגיד", "ונשא", "עונו"]
def paragraph13 : List String := ["אלא", "כי", "גמרי", "גזירה", "שוה", "למותר", "נדבה", "הוא", "דגמרי"]
def paragraph14 : List String := ["וכי", "תימא", "אין", "גזירה", "שוה", "למחצה", "גלי", "רחמנא", "גבי", "חטאת", "(ויקרא", "ד,", "לג)", "ושחט", "אותה", "לחטאת", "אותה", "לשמה", "כשירה", "שלא", "לשמה", "פסולה", "אבל", "כל", "קדשים", "בין", "לשמן", "בין", "שלא", "לשמן", "כשרים"]
def paragraph15 : List String := ["אלא", "מנחת", "חוטא", "ומנחת", "קנאות", "דפסולין", "שלא", "לשמן", "מנלן"]
def paragraph16 : List String := ["חטאת", "טעמא", "מאי", "משום", "דכתיב", "בה", "היא", "ה\"נ", "הא", "כתיב", "בהו", "היא"]
def paragraph17 : List String := ["אשם", "נמי", "הא", "כתיב", "ביה", "הוא", "ההוא", "הוא", "לאחר", "הקטרת", "אימורין", "הוא", "דכתיב"]
def paragraph18 : List String := ["כדתניא", "אבל", "אשם", "לא", "נאמר", "בו", "הוא", "אלא", "לאחר", "הקטרת", "אימורין", "הוא", "עצמו", "שלא", "הוקטרו", "אימוריו", "כשר"]
def context4ap7 : List String := ["דתני", "תנא", "קמיה", "דרב", "נחמן", "מנחת", "קנאות", "מותרה", "נדבה"]
def context4ap11 : List String := ["מאי", "נפקא", "מינה", "והא", "תנא", "דבי", "ר'", "ישמעאל", "(ויקרא", "יד,", "לט)", "ושב", "הכהן", "ובא", "הכהן", "זו", "היא", "שיבה", "זו", "היא", "ביאה"]
def context4ap19 : List String := ["ואלא", "הוא", "למה", "לי", "לכדרב", "הונא", "אמר", "רב", "אשם", "שניתק", "לרעייה", "ושחטו", "סתם", "כשר", "לשום", "עולה"]
def context4ap8 : List String := ["א\"ל", "שפיר", "קאמרת", "(במדבר", "ה,", "טו)", "מזכרת", "עון", "כתיב", "בה", "ובחטאת", "כתיב", "(ויקרא", "י,", "יז)", "ואותה", "נתן", "לכם", "לשאת", "את", "עון", "העדה", "מה", "חטאת", "מותרה", "נדבה", "אף", "מנחת", "קנאות", "מותרה", "נדבה", "וכחטאת", "מה", "חטאת", "פסולה", "שלא", "לשמה", "אף", "מנחת", "קנאות", "פסולה", "שלא", "לשמה"]
def context4ap20 : List String := ["ניתק", "אין", "לא", "ניתק", "לא", "אמר", "קרא", "הוא", "בהוייתו", "יהא:"]
def words : List String := paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17 ++ paragraph18

def transfer (received limit scope : Bool) := received && (!limit || scope)
def invalid (wrong earlyMarker : Bool) := wrong && earlyMarker
def relevant (marker indispensableStage : Bool) := marker && indispensableStage

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context4ap7.drop 2).take 3 = ["קמיה", "דרב", "נחמן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((context4ap11.drop 4).take 4 = ["תנא", "דבי", "ר'", "ישמעאל"]) else
  if p = «rav-huna» then decide ((context4ap19.drop 4).take 2 = ["לכדרב", "הונא"]) else
  if p = «rav» then decide ((context4ap19.drop 6).take 3 = ["אמר", "רב", "אשם"]) else
  false

theorem surplus (surplus : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (context4ap8.drop 22).take 9 = ["מה", "חטאת", "מותרה", "נדבה", "אף", "מנחת", "קנאות", "מותרה", "נדבה"] ∧
     (words.drop 1).take 6 = ["ליגמר", "עונו", "עונו", "מעון", "דשמיעת", "הקול"] ∧
     (words.drop 21).take 4 = ["למותר", "נדבה", "הוא", "דגמרי"]) ∧
    (transfer true true surplus = true ↔ surplus = true) := by
  refine ⟨by decide, ?_⟩
  cases surplus <;> decide

theorem restriction (r s : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 27).take 4 = ["אין", "גזירה", "שוה", "למחצה"] ∧
     (words.drop 41).take 6 = ["אותה", "לשמה", "כשירה", "שלא", "לשמה", "פסולה"]) ∧
    (transfer r false s ≠ transfer r true s ↔ r = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem twoMeals (w : Bool) :
    ((words.drop 57).take 8 = ["מנחת", "חוטא", "ומנחת", "קנאות", "דפסולין", "שלא", "לשמן", "מנלן"] ∧
     (words.drop 72).take 5 = ["ה\"נ", "הא", "כתיב", "בהו", "היא"]) ∧
    (invalid w true ≠ invalid w false ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem laterPronoun (w : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (context4ap20.drop 0).take 5 = ["ניתק", "אין", "לא", "ניתק", "לא"] ∧
     (words.drop 83).take 7 = ["ההוא", "הוא", "לאחר", "הקטרת", "אימורין", "הוא", "דכתיב"] ∧
     (words.drop 101).take 6 = ["הוא", "עצמו", "שלא", "הוקטרו", "אימוריו", "כשר"]) ∧
    (invalid w (relevant true false) = false ∧ (invalid w (relevant true true) = true ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.HowFarTheSharedWordCarries
