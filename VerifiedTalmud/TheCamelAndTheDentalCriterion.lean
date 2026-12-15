import VerifiedTalmud.Catalog
/-! 59a:8–9. Test the conjunction of rumination and absent upper teeth as a sufficient sign against the stated negative classification. This reply changes the dental premise only. It leaves the broader claim about all ruminants to subsequent discussion. -/
namespace Talmud.TheCamelAndTheDentalCriterion
open Catalog

def paragraph8 : List String := ["גמ׳", "תנו", "רבנן", "אלו", "הן", "סימני", "בהמה", "(ויקרא", "יא,", "ג)", "כל", "בהמה", "מפרסת", "פרסה", "וגו'", "כל", "בהמה", "שמעלת", "גרה", "בידוע", "שאין", "לה", "שינים", "למעלה", "וטהורה"]
def paragraph9 : List String := ["וכללא", "הוא", "והרי", "גמל", "דמעלה", "גרה", "הוא", "ואין", "לו", "שינים", "למעלה", "וטמא", "גמל", "ניבי", "אית", "ליה"]

def words : List String := paragraph8 ++ paragraph9
abbrev proposed (cud upper : Bool) := cud && !upper
abbrev exceptionFound (cud upper clean : Bool) := proposed cud upper && !clean

theorem textualCase  :
    ((words.drop 15).take 10 = ["כל", "בהמה", "שמעלת", "גרה", "בידוע", "שאין", "לה", "שינים", "למעלה", "וטהורה"] ∧
     (words.drop 27).take 10 = ["והרי", "גמל", "דמעלה", "גרה", "הוא", "ואין", "לו", "שינים", "למעלה", "וטמא"]) ∧
    (exceptionFound true false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Bool) :
    ((words.drop 37).take 4 = ["גמל", "ניבי", "אית", "ליה"]) ∧
    (exceptionFound true u false = false ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TheCamelAndTheDentalCriterion
