import VerifiedTalmud.Catalog
import VerifiedTalmud.ThePrivateAltarAsEvidence
/-! 84b:1, 84b:4–5, 84b:6–8, 84b:9–10, 84b:11. Compare disqualified items that have ascended. Restrict retention to items whose disqualification arose within the sacred service. In Rabbi Yehuda’s sequence distinguish the private altar precedent from the communal dispensation. Either can be present independently in its corresponding example. Treat wrong time as the premise for the wrong-place parallel and eligibility for communal service as a separate ground for the persons mentioned. Removing the analogy affects the former route alone. Reuse the distinction already made in the private altar discussion. The explicit inclusion supports retention even when the analogy is unavailable. In the stated night case compare a screen excluding sacrifice outside after an invalid slaughter with the reply allowing liability by comparison to slaughter and offering outside. Hold other requirements fixed. -/
namespace Talmud.IndependentSupportForRetention
open Catalog

def paragraph1 : List String := ["הכתוב", "ומיעט", "מרבה", "אני", "את", "אלו", "שהיה", "פסולן", "בקדש", "ומוציא", "אני", "את", "אלו", "שלא", "היה", "פסולן", "בקודש"]
def paragraph4 : List String := ["יוצא", "שהיוצא", "כשר", "בבמה"]
def paragraph5 : List String := ["טמא", "הואיל", "והותר", "לעבודת", "ציבור"]
def paragraph6 : List String := ["חוץ", "לזמנו", "הואיל", "ומרצה", "לפיגולו"]
def paragraph7 : List String := ["חוץ", "למקומו", "הואיל", "ואיתקש", "לחוץ", "לזמנו"]
def paragraph8 : List String := ["שקבלו", "פסולין", "וזרקו", "את", "דמו", "בהנך", "פסולי", "דחזו", "לעבודת", "ציבור"]
def paragraph9 : List String := ["וכי", "דנין", "דבר", "שלא", "בהכשרו", "מדבר", "שבהכשרו"]
def paragraph10 : List String := ["תנא", "אזאת", "תורת", "העולה", "ריבה", "סמיך", "ליה"]
def paragraph11 : List String := ["א\"ר", "יוחנן", "השוחט", "בהמה", "בלילה", "בפנים", "(המעלה", "בחוץ", "פטור", "בחוץ)", "והעלה", "בחוץ", "חייב"]
def context84ap11 : List String := ["ר\"ש", "אומר", "עולה", "אין", "לי", "אלא", "עולה", "כשרה", "מנין", "לרבות", "שנשחטה", "בלילה", "ושנשפך", "דמה", "ושיצא", "דמה", "חוץ", "לקלעים", "והלן", "והיוצא", "והטמא", "ושנשחט", "חוץ", "לזמנו", "וחוץ", "למקומו", "ושקבלו", "פסולין", "וזרקו", "את", "דמו"]
def context84ap12 : List String := ["הניתנין", "למטה", "שנתנן", "למעלה", "ולמעלה", "שנתנן", "למטה", "והניתנין", "בחוץ", "שנתנן", "בפנים", "בפנים", "שנתנן", "בחוץ"]
def context84ap13 : List String := ["ופסח", "וחטאת", "ששחטן", "שלא", "לשמן", "מנין", "ת\"ל", "תורת", "העולה", "ריבה", "תורה", "אחת", "לכל", "העולין", "שאם", "עלו", "לא", "ירדו"]
def context84ap14 : List String := ["יכול", "שאני", "מרבה", "הרובע", "והנרבע", "והמוקצה", "והנעבד", "ואתנן", "ומחיר", "וכלאים", "וטרפה", "ויוצא", "דופן", "ת\"ל", "זאת"]
def context84bp2 : List String := ["ורבי", "יהודה", "מייתי", "לה", "מהכא", "מפני", "מה", "אמרו", "לן", "בדם", "כשר"]
def context84ap15 : List String := ["ומה", "ראית", "לרבות", "את", "אלו", "ולהוציא", "את", "אלו", "אחר", "שריבה"]
def context85ap1 : List String := ["לא", "תהא", "פחותה", "משוחט", "בחוץ", "ומעלה", "בחוץ"]
def words : List String := paragraph1 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11

def keep (arrived faultInSacred : Bool) := arrived && faultInSacred

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context84ap11.drop 0).take 2 = ["ר\"ש", "אומר"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context84bp2.drop 1).take 1 = ["יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 62).take 1 = ["יוחנן"]) else
  false

theorem scopeOfTheInclusion (up s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context84ap15.drop 8).take 2 = ["אחר", "שריבה"] ∧
     (context84ap12.drop 0).take 2 = ["הניתנין", "למטה"] ∧
     (context84ap13.drop 7).take 3 = ["תורת", "העולה", "ריבה"] ∧
     (context84ap14.drop 3).take 2 = ["הרובע", "והנרבע"] ∧
     (words.drop 6).take 3 = ["שהיה", "פסולן", "בקדש"] ∧
     (words.drop 13).take 4 = ["שלא", "היה", "פסולן", "בקודש"]) ∧
    (keep up s ≠ up ↔ up = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases up <;> cases s <;> decide

theorem twoPrecedents (privateOk communal : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 4 = ["יוצא", "שהיוצא", "כשר", "בבמה"] ∧
     (words.drop 21).take 5 = ["טמא", "הואיל", "והותר", "לעבודת", "ציבור"]) ∧
    ((privateOk || communal) ≠ (privateOk && communal) ↔ privateOk ≠ communal) := by
  refine ⟨by decide, ?_⟩
  cases privateOk <;> cases communal <;> decide

theorem routesOfSupport (late transfer communal : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 3 = ["הואיל", "ומרצה", "לפיגולו"] ∧
     (words.drop 34).take 3 = ["ואיתקש", "לחוץ", "לזמנו"] ∧
     (words.drop 44).take 3 = ["דחזו", "לעבודת", "ציבור"]) ∧
    (((late && transfer), communal) ≠ (late, communal) ↔ late = true ∧ transfer = false) := by
  refine ⟨by decide, ?_⟩
  cases late <;> cases transfer <;> cases communal <;> decide

theorem theVerseRemains (d p : Bool) :
    ((words.drop 47).take 7 = ["וכי", "דנין", "דבר", "שלא", "בהכשרו", "מדבר", "שבהכשרו"] ∧
     (words.drop 55).take 6 = ["אזאת", "תורת", "העולה", "ריבה", "סמיך", "ליה"]) ∧
    (ThePrivateAltarAsEvidence.acceptedRoute d p false = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases p <;> decide

theorem nightAndOutside (out slaughterValid : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context85ap1.drop 0).take 7 = ["לא", "תהא", "פחותה", "משוחט", "בחוץ", "ומעלה", "בחוץ"] ∧
     (words.drop 63).take 4 = ["השוחט", "בהמה", "בלילה", "בפנים"] ∧
     (words.drop 71).take 3 = ["והעלה", "בחוץ", "חייב"]) ∧
    ((out && slaughterValid) ≠ out ↔ out = true ∧ slaughterValid = false) := by
  refine ⟨by decide, ?_⟩
  cases out <;> cases slaughterValid <;> decide

end Talmud.IndependentSupportForRetention
