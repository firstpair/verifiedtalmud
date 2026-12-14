import VerifiedTalmud.Catalog
/-! 28a:3–5. One report has four hundred, the other seven hundred. Abba Yosef ben Dostai and Yehuda the Ammonite convert have no catalog entry; Rabban Gamliel is abbreviated in the text. The flags record that a halakha was pending and that it was explained. -/
namespace Talmud.BenchesAddedThatDay
open Catalog

def paragraph3 : List String := ["ההוא", "יומא", "אתוספו", "כמה", "ספסלי", "א\"ר", "יוחנן", "פליגי", "בה", "אבא", "יוסף", "בן", "דוסתאי", "ורבנן", "חד", "אמר", "אתוספו", "ארבע", "מאה", "ספסלי", "וחד", "אמר", "שבע", "מאה", "ספסלי", "הוה", "קא", "חלשא", "דעתיה", "דר\"ג", "אמר", "דלמא", "ח\"ו", "מנעתי", "תורה", "מישראל", "אחזו", "ליה", "בחלמיה", "חצבי", "חיורי", "דמליין", "קטמא", "ולא", "היא", "ההיא", "ליתובי", "דעתיה", "הוא", "דאחזו", "ליה"]
def paragraph4 : List String := ["תנא", "עדיות", "בו", "ביום", "נשנית", "וכל", "היכא", "דאמרינן", "בו", "ביום", "ההוא", "יומא", "הוה", "ולא", "היתה", "הלכה", "שהיתה", "תלויה", "בבית", "המדרש", "שלא", "פירשוה", "ואף", "ר\"ג", "לא", "מנע", "עצמו", "מבית", "המדרש", "אפילו", "שעה", "אחת"]
def paragraph5 : List String := ["דתנן", "בו", "ביום", "בא", "יהודה", "גר", "עמוני", "לפניהם", "בבית", "המדרש", "אמר", "להם", "מה", "אני", "לבא", "בקהל"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev settled (pending explained : Bool) := !pending || explained

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 3 = ["יוחנן", "פליגי", "בה"]) else
  false

theorem textualCase (lo hi : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 11 = ["חד", "אמר", "אתוספו", "ארבע", "מאה", "ספסלי", "וחד", "אמר", "שבע", "מאה", "ספסלי"]) ∧
    (lo = 400 → hi = 700 → hi - lo = 300) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 64).take 9 = ["ולא", "היתה", "הלכה", "שהיתה", "תלויה", "בבית", "המדרש", "שלא", "פירשוה"]) ∧
    (settled p e = false ↔ p = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

end Talmud.BenchesAddedThatDay
