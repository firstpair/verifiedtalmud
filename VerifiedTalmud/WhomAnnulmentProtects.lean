import VerifiedTalmud.Catalog
/-! 79b:2–3, 79b:4, 79b:5, 79b:6–7. Limit the universe to vows of personal affliction and matters between the spouses. The duration account would let the second class revive on divorce. Test the husband’s own continuing interest after divorce under the two explanations, without a vow of personal affliction. Only the second test gives the prior annulment a continuing role for him. Replace the question of when by the question of whom the annulment protects. The result for others is independent of the husband only in cases of personal affliction. Compare avoiding the trigger with the risk of triggering an all-fruit ban, which Rabbi Yosei already classes as affliction. The possibility of washing matters even when abstention is possible. -/
namespace Talmud.WhomAnnulmentProtects
open Catalog

def paragraph2 : List String := ["גמ׳", "נדרי", "ענוי", "נפש", "הוא", "דמפר", "שאין", "בהן", "ענוי", "נפש", "אינו", "מפר", "והא", "תניא", "(במדבר", "ל,", "יז)", "בין", "איש", "לאשתו", "בין", "אב", "לבתו", "מלמד", "שהבעל", "מפר", "נדרים", "שבינו", "לבינה"]
def paragraph3 : List String := ["אמרי", "הלין", "והלין", "מפר", "מיהו", "ענוי", "נפש", "מפר", "לעולם", "אבל", "אין", "בהן", "ענוי", "נפש", "כדאיתה", "תחותיה", "הויא", "הפרה", "מכי", "מגרש", "לה", "חייל", "עלה", "נדרה", "בדברים", "שבינו", "לבינה", "שאין", "בהן", "ענוי", "נפש", "אבל", "יש", "בהן", "ענוי", "נפש", "לא", "חייל", "עליה", "נדרה"]
def paragraph4 : List String := ["ודברים", "שאין", "בהן", "ענוי", "נפש", "כי", "מגרש", "לה", "חיילא", "עלה", "והא", "תנן", "ר'", "יוחנן", "בן", "נורי", "אומר", "יפר", "שמא", "יגרשנה", "ותהא", "אסורה", "לו", "אלמא", "כי", "מגרש", "לה", "ומפר", "לה", "מעיקרא", "הויא", "הפרה"]
def paragraph5 : List String := ["אמרי", "הלין", "והלין", "הויא", "הפרה", "אלא", "נדרי", "ענוי", "נפש", "מפר", "בין", "לעצמו", "ובין", "לאחרים", "אין", "בהן", "ענוי", "נפש", "לעצמו", "מפר", "לאחרים", "אינו", "מפר", "והכי", "קתני", "אלו", "נדרים", "שהוא", "מפר", "בין", "לעצמו", "ובין", "לאחרים", "נדרים", "שיש", "בהן", "ענוי", "נפש"]
def paragraph6 : List String := ["אם", "ארחץ", "היכי", "קאמר", "אילימא", "דאמרה", "קונם", "פירות", "עולם", "עלי", "אם", "ארחץ", "למה", "לה", "הפרה", "לא", "תרחץ", "ולא", "ליתסרן", "פירות", "עולם", "אלו", "עלה"]
def paragraph7 : List String := ["ועוד", "בהא", "לימא", "ר'", "יוסי", "אין", "אלו", "נדרי", "ענוי", "נפש", "דלמא", "רחצה", "ואיתסרו", "פירות", "עולם", "עלה"]
def context79bp1 : List String := ["אמר", "רבי", "יוסי", "אין", "אלו", "נדרי", "ענוי", "נפש", "ואלו", "הן", "נדרי", "ענוי", "נפש", "אמרה", "קונם", "פירות", "העולם", "עלי", "הרי", "זה", "יכול", "להפר", "פירות", "מדינה", "זו", "עלי", "יביא", "לה", "ממדינה", "אחרת", "פירות", "חנווני", "זה", "עלי", "אינו", "יכול", "להפר", "ואם", "לא", "היתה", "פרנסתו", "אלא", "ממנו", "הרי", "זה", "יפר", "דברי", "רבי", "יוסי"]
def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7

def firstReading (distress married : Bool) := distress || married
def secondReading (distress sameHusband : Bool) := distress || sameHusband
def fruitBan (washed conditional : Bool) := washed && conditional

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 82).take 3 = ["יוחנן", "בן", "נורי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 166).take 3 = ["יוסי", "אין", "אלו"]) else
  false

theorem duration (a : Bool) :
    ((words.drop 26).take 3 = ["נדרים", "שבינו", "לבינה"] ∧
     (words.drop 34).take 4 = ["ענוי", "נפש", "מפר", "לעולם"]) ∧
    (firstReading a true ≠ firstReading a false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem objection :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 86).take 6 = ["יפר", "שמא", "יגרשנה", "ותהא", "אסורה", "לו"]) ∧
    (firstReading false false ≠ secondReading false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem scope (a : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 111).take 4 = ["בין", "לעצמו", "ובין", "לאחרים"] ∧
     (words.drop 119).take 5 = ["לעצמו", "מפר", "לאחרים", "אינו", "מפר"]) ∧
    (secondReading a true ≠ secondReading a false ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem washing (w : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (context79bp1.drop 14).take 8 = ["קונם", "פירות", "העולם", "עלי", "הרי", "זה", "יכול", "להפר"] ∧
     (words.drop 154).take 8 = ["לא", "תרחץ", "ולא", "ליתסרן", "פירות", "עולם", "אלו", "עלה"] ∧
     (words.drop 172).take 6 = ["דלמא", "רחצה", "ואיתסרו", "פירות", "עולם", "עלה"]) ∧
    (fruitBan w true ≠ fruitBan false true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WhomAnnulmentProtects
