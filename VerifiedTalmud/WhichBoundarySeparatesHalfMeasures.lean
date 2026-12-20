import VerifiedTalmud.Catalog
/-! 55b:4. The initial inference from Ravin’s report limits the extension to pe’a and purity. Under that inference the presence of the boundary alone cannot separate the two deposits. Take the view that distinct domains prevent combination and assume both halves remain in place. The proposed boundary matters only within a single lapse. -/
namespace Talmud.WhichBoundarySeparatesHalfMeasures
open Catalog

def words : List String := ["אבל", "לשבת", "לא"]
def context55bp5 : List String := ["רבא", "אמר", "אפילו", "לענין", "שבת", "דתניא", "הוציא", "חצי", "גרוגרת", "לרשות", "הרבים", "והניחה", "וחזר", "והוציא", "חצי", "גרוגרת", "אחרת", "בהעלם", "אחד", "חייב", "בשני", "העלמות", "פטור"]
def context55ap9 : List String := ["אמר", "רב", "אסי", "א\"ר", "יוחנן", "המצר", "והחצב", "מפסיקין", "בנכסי", "הגר", "אבל", "לענין", "פאה", "וטומאה", "לא", "כי", "אתא", "רבין", "אמר", "רבי", "יוחנן", "אפילו", "לפאה", "וטומאה"]


def joinHalves (oneLapse marker counts : Bool) := oneLapse && !(marker && counts)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context55bp5.drop 0).take 2 = ["רבא", "אמר"]) else
  false

theorem initialInference (same marker : Bool) :
    ((context55ap9.drop 15).take 9 = ["כי", "אתא", "רבין", "אמר", "רבי", "יוחנן", "אפילו", "לפאה", "וטומאה"] ∧
     (words.drop 0).take 3 = ["אבל", "לשבת", "לא"]) ∧
    (joinHalves same marker false = same) := by
  refine ⟨by decide, ?_⟩
  cases same <;> cases marker <;> decide

theorem extension (same marker : Bool) :
    (inPassage «rava» = true ∧
     (context55bp5.drop 6).take 6 = ["הוציא", "חצי", "גרוגרת", "לרשות", "הרבים", "והניחה"] ∧
     (words.drop 1).take 2 = ["לשבת", "לא"]) ∧
    ((joinHalves same marker false ≠ joinHalves same marker true ↔ same = true ∧ marker = true)) := by
  refine ⟨by decide, ?_⟩
  cases same <;> cases marker <;> decide

end Talmud.WhichBoundarySeparatesHalfMeasures
