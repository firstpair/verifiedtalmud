import VerifiedTalmud.Catalog
/-! 20b:18–22. Keep immediacy fixed and compare the two bundled permissions. True marks the initial proposal for the house. Use the reported house counterexample without deciding the subsequent reconciliation. Compare with a consecrated field permitting both methods. -/
namespace Talmud.ImmediateAndPartialRedemption
open Catalog

def paragraph18 : List String := ["האי", "מוכר", "בית", "בבתי", "ערי", "חומה", "נמי", "הואיל", "והורע", "כחו", "שאם", "מלאה", "לו", "שנה", "תמימה", "ולא", "נגאלה", "נחלט", "יפה", "כחו", "שלוה", "וגואל", "וגואל", "לחצאין"]
def paragraph19 : List String := ["איתיביה", "(ויקרא", "כז,", "יט)", "אם", "גאל", "יגאל", "מלמד", "שלוה", "וגואל", "וגואל", "לחצאין"]
def paragraph20 : List String := ["שיכול", "והלא", "דין", "הוא", "ומה", "מוכר", "שדה", "אחוזה", "שיפה", "כחו", "שאם", "הגיע", "יובל", "ולא", "נגאלה", "חוזרת", "לבעליה", "ביובל", "הורע", "כחו", "שאין", "לוה", "וגואל", "וגואל", "לחצאין", "מקדיש", "שהורע", "כחו", "שאם", "הגיע", "יובל", "ולא", "נגאלה", "יוצאה", "לכהנים", "ביובל", "אינו", "דין", "שהורע", "כחו", "שאין", "לוה", "וגואל", "וגואל", "לחצאין"]
def paragraph21 : List String := ["מה", "למוכר", "שדה", "אחוזה", "שכן", "הורע", "כחו", "ליגאל", "מיד", "תאמר", "במקדיש", "שיפה", "כחו", "ליגאל", "מיד"]
def paragraph22 : List String := ["מוכר", "בית", "בבתי", "ערי", "חומה", "יוכיח", "שיפה", "כחו", "ליגאל", "מיד", "ואין", "לוה", "וגואל", "וגואל", "לחצאין", "לא", "קשיא"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22
abbrev options (immediate borrow partialAllowed : Bool) := (immediate, borrow && partialAllowed)
abbrev houseReading (earlier : Bool) := options true earlier earlier

theorem textualCase (r : Bool) :
    ((words.drop 18).take 6 = ["יפה", "כחו", "שלוה", "וגואל", "וגואל", "לחצאין"] ∧
     (words.drop 31).take 5 = ["מלמד", "שלוה", "וגואל", "וגואל", "לחצאין"]) ∧
    ((houseReading r).1 = (houseReading (!r)).1 ∧ (houseReading r).2 ≠ (houseReading (!r)).2) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 90).take 6 = ["תאמר", "במקדיש", "שיפה", "כחו", "ליגאל", "מיד"] ∧
     (words.drop 96).take 15 = ["מוכר", "בית", "בבתי", "ערי", "חומה", "יוכיח", "שיפה", "כחו", "ליגאל", "מיד", "ואין", "לוה", "וגואל", "וגואל", "לחצאין"]) ∧
    (options true true true ≠ houseReading r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ImmediateAndPartialRedemption
