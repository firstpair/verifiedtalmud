import VerifiedTalmud.Catalog
/-! 37a:9. Rav Safra reports Rav Hiyya at 37a:8. A clause is taught incidentally only when its act takes place where the other act does. A clause that is not incidental is subject to the condition stated with it. The Gemara still treats this as no full proof. -/
namespace Talmud.LeaningAndLeavingInDifferentPlaces
open Catalog

def words : List String := ["הכי", "השתא", "התם", "נוטלין", "ומחזירין", "בחד", "מקום", "הוא", "תנא", "נוטלין", "משום", "מחזירין", "אלא", "הכא", "סומכין", "בחד", "מקום", "הוא", "ומקיימין", "בחד", "מקום", "הוא"]

def context37ap8 : List String := ["תא", "שמע", "דאמר", "רב", "ספרא", "אמר", "רב", "חייא", "קטמה", "ונתלבתה", "סומכין", "לה", "ומקיימין", "עליה", "ונוטלין", "ממנה", "ומחזירין", "לה", "שמע", "מינה", "לסמוך", "נמי", "קטמה", "אין", "לא", "קטמה", "לא", "ולטעמיך", "נוטלין", "ממנה", "דקתני", "קטמה", "אין", "לא", "קטמה", "לא", "אלא", "תנא", "נוטלין", "משום", "מחזירין", "הכא", "נמי", "תנא", "סומכין", "משום", "מקיימין"]
abbrev incidental2161 (samePlace : Bool) := samePlace
abbrev carries2161 (incidental : Bool) := !incidental
def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((context37ap8.drop 3).take 2 = ["רב", "ספרא"]) else
  if p = «rabbi-chiyya» then decide ((context37ap8.drop 6).take 2 = ["רב", "חייא"]) else
  false

theorem textualCase  :
    (inPassage «rav-safra» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 2).take 6 = ["התם", "נוטלין", "ומחזירין", "בחד", "מקום", "הוא"] ∧
     (words.drop 12).take 10 = ["אלא", "הכא", "סומכין", "בחד", "מקום", "הוא", "ומקיימין", "בחד", "מקום", "הוא"]) ∧
    (incidental2161 true = true ∧ incidental2161 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rav-safra» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 14).take 8 = ["סומכין", "בחד", "מקום", "הוא", "ומקיימין", "בחד", "מקום", "הוא"]) ∧
    (carries2161 (incidental2161 s) = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LeaningAndLeavingInDifferentPlaces
