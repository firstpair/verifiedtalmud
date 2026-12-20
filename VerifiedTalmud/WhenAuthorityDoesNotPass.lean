import VerifiedTalmud.Catalog
/-! 70b:2–3, 70b:4–5, 70b:6–7, 70b:8–9. Assume the father’s house clause already deals with vows the betrothed had not encountered. The proposed further grant adds precisely the previously disclosed cases, subject to the remaining conditions. Apply the analogy to the father’s death to rule out automatic acquisition. The alternative case of a woman already grown at betrothal is independent of this route. Use elapsed days and completed months as separate inputs, avoiding any fixed conversion. Contrast a grown woman with the separate twelve-month case. Model the two proposed arrangements. One supplies a setting for Rabbi Eliezer’s disagreement elsewhere. The other preserves parallel phrasing here. Either supplies a role for both occurrences. -/
namespace Talmud.WhenAuthorityDoesNotPass
open Catalog

def paragraph2 : List String := ["אימא", "ה\"מ", "בנדרי'", "שלא", "נראו", "לארוס", "אבל", "בנדרים", "שנראו", "לארוס", "לא", "מצי", "מיפר", "אב"]
def paragraph3 : List String := ["אי", "בנדרים", "שלא", "נראו", "לארוס", "מבנעוריה", "בית", "אביה", "נפקא"]
def paragraph4 : List String := ["בזה", "יפה", "כח", "האב", "מכח", "הבעל", "כו'", "ה\"ד"]
def paragraph5 : List String := ["אילימא", "שקידשה", "כשהיא", "נערה", "ובגרה", "מכדי", "מיתה", "מוציאה", "ובגרות", "מוציאה", "מרשות", "אב", "מה", "מיתה", "לא", "נתרוקנה", "רשות", "לבעל", "אף", "בגרות", "לא", "נתרוקנה", "רשות", "לבעל"]
def paragraph6 : List String := ["אלא", "שקידשה", "כשהיא", "בוגרת", "הא", "תנינא", "חדא", "זימנא", "הבוגר'", "ששהתה", "י\"ב", "חדש"]
def paragraph7 : List String := ["הא", "גופא", "קשיא", "אמרת", "הבוגרת", "ששהתה", "שנים", "עשר", "חדש", "בבוגרת", "למה", "לי", "שנים", "עשר", "חדש", "בוגרת", "בל'", "יום", "סגי", "לה", "תני", "בוגרת", "וששהתה", "י\"ב", "חדש"]
def paragraph8 : List String := ["מ\"מ", "קשיא", "איבעית", "אימא", "הכא", "דוקא", "ובוגרת", "קתני", "התם", "משום", "דבעי", "איפלוגי", "ר\"א", "ורבנן"]
def paragraph9 : List String := ["איבעית", "אימא", "בוגרת", "דוקא", "ואיידי", "דנסיב", "רישא", "בזה", "נסיב", "סיפא", "נמי", "בזה"]
def context70bp1 : List String := ["מקיש", "קודמי", "הויה", "שניה", "לקודמי", "הויה", "ראשונה", "מה", "קודמי", "הויה", "ראשונה", "אב", "מיפר", "לחודיה", "אף", "קודמי", "הויה", "שניה", "אב", "מיפר", "לחודיה"]
def context70ap5 : List String := ["מתני׳", "מת", "האב", "לא", "נתרוקנה", "רשות", "לבעל", "מת", "הבעל", "נתרוקנה", "רשות", "לאב", "בזה", "יפה", "כח", "האב", "מכח", "הבעל"]
def context73bp1 : List String := ["מתני׳", "בוגרת", "ששהתה", "י\"ב", "חדש", "ואלמנה", "ל'", "יום", "ר'", "אליעזר", "אומר", "הואיל", "ובעלה", "חייב", "במזונותיה", "יפר", "וחכ\"א", "אין", "הבעל", "מיפר", "עד", "שתכנס", "לרשותו"]
def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9

def covered (seen extra : Bool) := !seen || extra
def independent (adultAtStart acquiredShare : Bool) := adultAtStart || acquiredShare
def due (adult : Bool) (days months : Nat) : Prop := if adult then 30 ≤ days else 12 ≤ months

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 104).take 1 = ["ר\"א"]) else
  false

theorem disclosure (s : Bool) :
    ((context70bp1.drop 14).take 7 = ["אף", "קודמי", "הויה", "שניה", "אב", "מיפר", "לחודיה"] ∧
     (words.drop 6).take 8 = ["אבל", "בנדרים", "שנראו", "לארוס", "לא", "מצי", "מיפר", "אב"] ∧
     (words.drop 19).take 4 = ["מבנעוריה", "בית", "אביה", "נפקא"]) ∧
    (covered s true ≠ covered s false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem maturity (a : Bool) :
    ((context70ap5.drop 1).take 6 = ["מת", "האב", "לא", "נתרוקנה", "רשות", "לבעל"] ∧
     (words.drop 23).take 6 = ["בזה", "יפה", "כח", "האב", "מכח", "הבעל"] ∧
     (words.drop 43).take 12 = ["מה", "מיתה", "לא", "נתרוקנה", "רשות", "לבעל", "אף", "בגרות", "לא", "נתרוקנה", "רשות", "לבעל"]) ∧
    (independent a true ≠ independent a false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem waiting (d m : Nat) :
    ((words.drop 55).take 4 = ["אלא", "שקידשה", "כשהיא", "בוגרת"] ∧
     (words.drop 82).take 5 = ["בוגרת", "בל'", "יום", "סגי", "לה"]) ∧
    ((due true d m ∧ ¬ due false d m) ↔ 30 ≤ d ∧ m < 12) := by
  refine ⟨by decide, ?_⟩
  simp [due]

theorem repetition (p : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context73bp1.drop 9).take 7 = ["אליעזר", "אומר", "הואיל", "ובעלה", "חייב", "במזונותיה", "יפר"] ∧
     (words.drop 103).take 3 = ["איפלוגי", "ר\"א", "ורבנן"] ∧
     (words.drop 110).take 8 = ["ואיידי", "דנסיב", "רישא", "בזה", "נסיב", "סיפא", "נמי", "בזה"]) ∧
    ((p || !p) = true ∧ (p && !p) = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WhenAuthorityDoesNotPass
