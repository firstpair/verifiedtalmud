import VerifiedTalmud.Catalog
/-! 23a:8–9. The flags mark that he declared beforehand that his future vows are void and that he remembers this when vowing. Rabbi Eliezer ben Yaakov (left unnamed: the catalog’s two entries for him cannot be told apart) requires that he remember at the time of the vow. The flags mark the advance declaration and that the invited guest heard it. A guest who knows the vow is void will not come to eat, so the vow would not achieve its purpose. -/
namespace Talmud.VoidingFutureVowsInAdvance
open Catalog

def paragraph8 : List String := ["מתני׳", "רבי", "אליעזר", "בן", "יעקב", "אומר", "אף", "הרוצה", "להדיר", "את", "חבירו", "שיאכל", "אצלו", "יאמר", "לו", "כל", "נדר", "שאני", "עתיד", "לידור", "הוא", "בטל", "ובלבד", "שיהא", "זכור", "בשעת", "הנדר"]
def paragraph9 : List String := ["גמ׳", "וכיוון", "דאמר", "כל", "נדר", "שאני", "עתיד", "לידור", "יהא", "בטל", "לא", "שמע", "ליה", "ולא", "אתי", "בהדיה"]

def words : List String := paragraph8 ++ paragraph9
abbrev vowVoid (declaredBefore remembers : Bool) : Bool := declaredBefore && remembers
abbrev guestComes (declaredBefore heardIt : Bool) : Bool := !(declaredBefore && heardIt)

theorem textualCase (d : Bool) :
    ((words.drop 22).take 5 = ["ובלבד", "שיהא", "זכור", "בשעת", "הנדר"]) ∧
    (vowVoid true true = true ∧ vowVoid d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (h : Bool) :
    ((words.drop 37).take 6 = ["לא", "שמע", "ליה", "ולא", "אתי", "בהדיה"]) ∧
    (guestComes true true = false ∧ guestComes false h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.VoidingFutureVowsInAdvance
