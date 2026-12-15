import VerifiedTalmud.Catalog
/-! 40a:2–4. In the objection to the initial formulation under Rava, model priestly eating as required for this account of atonement. Compare the intermediate permission to substitute another priest with the final personal obligation, using a single designated portion. -/
namespace Talmud.OptionalEaterAndObligatoryEating
open Catalog

def paragraph2 : List String := ["בשלמא", "לרבא", "דאמר", "הא", "מני", "רבנן", "היא", "הכא", "הכי", "קאמר", "מצות", "תאכל", "במקום", "קדוש", "מצוה", "שבתחלה", "היתה", "עליו", "בכלל", "היתר", "רצה", "אוכלה", "רצה", "אינו", "אוכלה", "(נאסרה", "חזרה", "והותרה", "יכול", "תחזור", "להיתירה", "הראשון)", "רצה", "אוכלה", "רצה", "אינו", "אוכלה"]
def paragraph3 : List String := ["רצה", "אינו", "אוכלה", "והכתיב", "(שמות", "כט,", "לג)", "ואכלו", "אותם", "אשר", "כופר", "בהם", "מלמד", "שהכהנים", "אוכלים", "ובעלים", "מתכפרין"]
def paragraph4 : List String := ["אלא", "רצה", "הוא", "אוכלה", "רצה", "כהן", "אחר", "אוכלה", "ת\"ל", "מצות", "תאכל", "במקום", "קדוש", "מצוה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev priestlyEating (self other : Bool) := self || other

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["לרבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 2 = ["בשלמא", "לרבא"] ∧
     (words.drop 20).take 5 = ["רצה", "אוכלה", "רצה", "אינו", "אוכלה"] ∧
     (words.drop 49).take 5 = ["מלמד", "שהכהנים", "אוכלים", "ובעלים", "מתכפרין"]) ∧
    (priestlyEating false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 54).take 8 = ["אלא", "רצה", "הוא", "אוכלה", "רצה", "כהן", "אחר", "אוכלה"] ∧
     (words.drop 62).take 6 = ["ת\"ל", "מצות", "תאכל", "במקום", "קדוש", "מצוה"]) ∧
    (priestlyEating s o = true ∧ s = false ↔ s = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.OptionalEaterAndObligatoryEating
