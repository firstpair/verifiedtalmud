import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 7a:5–6. A true flag means the person is subject to the prohibition of anointing himself. The grandson is not subject to the restriction on the oil. The passage then asks why the anointing oil differs. -/
namespace Talmud.AnointingAndApplying
open Catalog

def paragraph5 : List String := ["גופא", "תני", "תנא", "קמיה", "דר'", "אלעזר", "כל", "שישנו", "בסך", "ישנו", "בבל", "ייסך", "וכל", "שאינו", "בסך", "אינו", "בבל", "ייסך", "א\"ל", "שפיר", "קאמרת", "לא", "ייסך", "כתיב", "וקרי", "ביה", "לא", "יסיך"]
def paragraph6 : List String := ["תני", "רב", "חנניה", "קמיה", "דרבא", "מנין", "לכהן", "גדול", "שנטל", "משמן", "המשחה", "שעל", "ראשו", "ונתן", "על", "בני", "מעיו", "מנין", "שהוא", "חייב", "שנאמר", "(שמות", "ל,", "לב)", "על", "בשר", "אדם", "לא", "ייסך", "א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "מ\"ש", "מהא", "דתניא", "כהן", "שסך", "בשמן", "של", "תרומה", "בן", "בתו", "ישראל", "מתעגל", "בו", "ואינו", "חושש"]

def words : List String := paragraph5 ++ paragraph6
abbrev barred (subject : Bool) := subject

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 31).take 2 = ["קמיה", "דרבא"]) else
  if p = «rav-aha-b-rava» then decide ((words.drop 59).take 3 = ["אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 63).take 1 = ["אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((paragraph5.drop 4).take 2 = ["דר'", "אלעזר"]) else
  if p = «rav-hananya» then decide ((paragraph6.drop 1).take 2 = ["רב", "חנניה"]) else
  false

theorem textualCase (a b : Bool) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rav-hananya» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 6).take 12 = ["כל", "שישנו", "בסך", "ישנו", "בבל", "ייסך", "וכל", "שאינו", "בסך", "אינו", "בבל", "ייסך"]) ∧
    (barred a = barred b ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s : Bool) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rav-hananya» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 72).take 7 = ["בן", "בתו", "ישראל", "מתעגל", "בו", "ואינו", "חושש"]) ∧
    (barred s = false ↔ s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AnointingAndApplying
