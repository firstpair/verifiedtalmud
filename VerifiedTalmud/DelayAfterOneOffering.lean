import VerifiedTalmud.Catalog
/-! 4b:1, 4b:2–3, 4b:4–5. Count the three offerings once each. One suffices for shaving, but the text rejects the proposed inference that delay would then be immaterial. Model the proposed explanation from atonement or access to sacred food. Neither example distinguishes it from the inclusive rule. The nazirite, as characterized by the objection, does. Assume all other conditions for annulment, including the proper relationship, are independently tested. Compare the restrictive analogy with the extension to a nazirite undertaking of fixed duration. -/
namespace Talmud.DelayAfterOneOffering
open Catalog

def paragraph1 : List String := ["ואם", "גילח", "על", "אחת", "משלשתן", "יצא", "לא", "ליעבור", "עליה", "בבל", "תאחר", "קמ''ל"]
def paragraph2 : List String := ["ואיבעית", "אימא", "מאי", "חדושיה", "משום", "דלא", "מתפיסו", "בנדר", "והא", "דקא", "קשיא", "לך", "חטאת", "חלב", "חטאת", "חלב", "קאתיא", "לכפרה", "חטאת", "נזיר", "למאי", "אתיא"]
def paragraph3 : List String := ["והרי", "חטאת", "יולדת", "דלא", "אתיא", "לכפרה", "ועבר", "עלה", "משום", "בל", "תאחר", "ההיא", "קא", "שריא", "לה", "למיכל", "בקדשי'"]
def paragraph4 : List String := ["אמר", "מר", "ומה", "נדרים", "האב", "מיפר", "נדרי", "בתו", "ובעל", "מיפר", "נדרי", "אשתו", "אף", "נזירות", "האב", "מיפר", "נזירות", "בתו", "ובעל", "מיפר", "נזירות", "אשתו", "למה", "לי", "היקשא", "תיתי", "במה", "מצינו", "מנדרים"]
def paragraph5 : List String := ["דילמא", "גבי", "נדרים", "הוא", "דמיפר", "משום", "דלא", "אית", "ליה", "קיצותא", "אבל", "גבי", "נזירות", "דאית", "ליה", "קיצותא", "דסתם", "נזירות", "ל'", "יום", "אימא", "לא", "קמ''ל"]
def context4ap12 : List String := ["אלא", "מאי", "חידושיה", "דסד''א", "הואיל"]
def context4ap9 : List String := ["מאי", "חידוש", "אילימא", "דלא", "מתפיס", "ליה", "לחטאת", "נזיר", "בנדר", "הרי", "חטאת", "חלב", "שאין", "מתפיסה", "בנדר", "ועובר", "בבל", "תאחר"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5

def unexempt (due atones releases : Bool) := due && (atones || releases)

theorem stillDue (n : Nat) :
    ((context4ap12.drop 0).take 5 = ["אלא", "מאי", "חידושיה", "דסד''א", "הואיל"] ∧
     (words.drop 0).take 11 = ["ואם", "גילח", "על", "אחת", "משלשתן", "יצא", "לא", "ליעבור", "עליה", "בבל", "תאחר"]) ∧
    (n ≤ 3 → (1 ≤ n ∧ 0 < 3 - n ↔ n = 1 ∨ n = 2)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem obstacles (a r : Bool) :
    ((context4ap9.drop 9).take 6 = ["הרי", "חטאת", "חלב", "שאין", "מתפיסה", "בנדר"] ∧
     (words.drop 26).take 4 = ["חטאת", "חלב", "קאתיא", "לכפרה"] ∧
     (words.drop 45).take 5 = ["ההיא", "קא", "שריא", "לה", "למיכל"]) ∧
    (unexempt true a r ≠ true ↔ a = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases r <;> decide

theorem fixedTerm (p r f : Bool) :
    ((words.drop 55).take 8 = ["האב", "מיפר", "נדרי", "בתו", "ובעל", "מיפר", "נדרי", "אשתו"] ∧
     (words.drop 90).take 6 = ["אבל", "גבי", "נזירות", "דאית", "ליה", "קיצותא"]) ∧
    ((p && r) ≠ (p && r && !f) ↔ p = true ∧ r = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases r <;> cases f <;> decide

end Talmud.DelayAfterOneOffering
