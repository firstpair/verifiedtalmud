import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 11b:10–11. Amounts are in dinars, with one maneh equal to one hundred. Rabbi Meir assigns two hundred either way. Amounts are in dinars. -/
namespace Talmud.RecognizedConvertKetubah
open Catalog

def paragraph10 : List String := ["אלא", "אמר", "רבא", "בין", "הכיר", "בה", "ובין", "לא", "הכיר", "בה", "לר\"מ", "מאתים", "לרבנן", "הכיר", "בה", "מנה", "לא", "הכיר", "בה", "ולא", "כלום"]
def paragraph11 : List String := ["והדר", "ביה", "רבא", "דתניא", "כיצד", "הוצאת", "שם", "רע", "בא", "לבית", "דין", "ואמר", "פלוני", "לא", "מצאתי", "לבתך", "בתולים", "אם", "יש", "עדים", "שזינתה", "תחתיו", "יש", "לה", "כתובה", "מנה", "אם", "יש", "עדים", "שזינתה", "תחתיו", "בת", "סקילה", "היא", "הכי", "קאמר", "אם", "יש", "עדים", "שזינתה", "תחתיו", "בסקילה", "זינתה", "מעיקרא", "יש", "לה", "כתובה", "מנה"]

def words : List String := paragraph10 ++ paragraph11
abbrev sagesSum (knew : Bool) : Nat := if knew then 100 else 0

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((paragraph10.drop 10).take 1 = ["לר\"מ"]) else
  false

theorem textualCase  :
    (participant «rabbi-meir» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 12).take 9 = ["לרבנן", "הכיר", "בה", "מנה", "לא", "הכיר", "בה", "ולא", "כלום"]) ∧
    (sagesSum true = 100 ∧ sagesSum false = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Nat) :
    (participant «rabbi-meir» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 38).take 9 = ["אם", "יש", "עדים", "שזינתה", "תחתיו", "יש", "לה", "כתובה", "מנה"]) ∧
    (m = 100 → 200 - m = 100)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RecognizedConvertKetubah
