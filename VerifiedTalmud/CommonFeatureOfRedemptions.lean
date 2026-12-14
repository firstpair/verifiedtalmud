import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 21a:5–7. Rav Aḥa Sava presents this derivation to Rav Ashi. He notes that the sources are weak as to redemption in the second year while one who consecrates is strong. Ravina, whom he addresses, is not linked because two sages bear the name. -/
namespace Talmud.CommonFeatureOfRedemptions
open Catalog

def paragraph5 : List String := ["א\"ל", "רב", "אחא", "סבא", "לרב", "אשי", "משום", "דאיכא", "למימר", "ניהדר", "דינא", "תיתי", "במה", "הצד", "מוכר", "שדה", "אחוזה", "יוכיח", "שיפה", "כחו", "ליגאל", "לעולם", "ואין", "לוה", "וגואל", "וגואל", "לחצאין", "מה", "למוכר", "שדה", "אחוזה", "שכן", "הורע", "כחו", "ליגאל", "מיד", "מוכר", "בית", "בבתי", "ערי", "חומה", "יוכיח"]
def paragraph6 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שנגאלין", "ואין", "לוה", "וגואל", "וגואל", "לחצאין", "אף", "אני", "אביא", "מקדיש", "שנגאל", "ואין", "לוה", "וגואל", "וגואל", "לחצאין"]
def paragraph7 : List String := ["א\"ל", "מר", "זוטרא", "בריה", "דרב", "מרי", "לרבינא", "איכא", "למיפרך", "מה", "להצד", "השוה", "שבהן", "שכן", "הורע", "כחם", "ליגאל", "בשנה", "שניה", "תאמר", "במקדיש", "שיפה", "כחו", "ליגאל", "בשנה", "שניה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev mayBorrowOrSplit (inCommonClass : Bool) := !inCommonClass
abbrev analogyHolds (sourceWeakInSecondYear targetWeakInSecondYear : Bool) := sourceWeakInSecondYear == targetWeakInSecondYear

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-sava» then decide ((words.drop 2).take 2 = ["אחא", "סבא"]) else
  if p = «rav-ashi» then decide ((words.drop 4).take 2 = ["לרב", "אשי"]) else
  if p = «mar-zutra-b-rav-mari» then decide ((words.drop 69).take 5 = ["מר", "זוטרא", "בריה", "דרב", "מרי"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-sava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 49).take 9 = ["הצד", "השוה", "שבהן", "שנגאלין", "ואין", "לוה", "וגואל", "וגואל", "לחצאין"]) ∧
    (mayBorrowOrSplit true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-aha-sava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «mar-zutra-b-rav-mari» = true ∧
     (words.drop 81).take 6 = ["שכן", "הורע", "כחם", "ליגאל", "בשנה", "שניה"]) ∧
    (analogyHolds a b = true ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.CommonFeatureOfRedemptions
