import VerifiedTalmud.Catalog
/-! 33a:2–3. Asked. Not found. -/
namespace Talmud.InclusivePriorProhibition
open Catalog

def paragraph2 : List String := ["ומאי", "איסור", "כולל", "איכא", "הכא", "בשלמא", "זר", "מעיקרא", "שרי", "במלאכה", "ואסור", "בעבודה", "אתיא", "לה", "שבת", "מגו", "דקא", "מיתסר", "במלאכה", "מיתסר", "נמי", "בעבודה"]
def paragraph3 : List String := ["בעל", "מום", "מעיקרא", "שרי", "באכילה", "ואסור", "בעבודה", "איטמי", "ליה", "מגו", "דקא", "מיתסר", "באכילה", "מיתסר", "נמי", "בעבודה", "אלא", "מליקה", "בבת", "אחת", "היא", "דמשכחת", "לה", "באיסור", "כולל", "לא", "משכחת", "לה"]

def words : List String := paragraph2 ++ paragraph3
abbrev found5383 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["ומאי", "איסור", "כולל", "איכא", "הכא"]) ∧
    (found5383 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 12 = ["אלא", "מליקה", "בבת", "אחת", "היא", "דמשכחת", "לה", "באיסור", "כולל", "לא", "משכחת", "לה"]) ∧
    (found5383 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InclusivePriorProhibition
