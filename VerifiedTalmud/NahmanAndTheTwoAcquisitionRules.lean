import VerifiedTalmud.Catalog
/-! 71a:11–14. Read the negative report as excluding the ordinary terms and the positive report as requiring some available terms. The two reports then force a unique assignment to the two forms distinguished by Rav Naḥman bar Yitzḥak. Assign the cited exclusion of son and daughter to the alternative terms. Combined with the two reports this fixes all four entries and excludes a single undifferentiated form of acquisition. -/
namespace Talmud.NahmanAndTheTwoAcquisitionRules
open Catalog

def paragraph11 : List String := ["אמר", "מר", "ולא", "לך", "אלא", "לגר", "שנא'", "לגר", "למימרא", "דגר", "קני", "עבד", "עברי", "ורמינהי", "אין", "הגר", "נקנה", "בעבד", "עברי", "ואין", "אשה", "וגר", "קונין", "עבד", "עברי"]
def paragraph12 : List String := ["גר", "לא", "נקנה", "בעבד", "עברי", "(ויקרא", "כה,", "מא)", "ושב", "אל", "משפחתו", "בעינן", "והא", "ליכא", "ואין", "אשה", "וגר", "קונין", "עבד", "עברי", "אשה", "לאו", "אורח", "ארעא", "גר", "נמי", "גמירי", "דמקני", "קני", "דלא", "מקני", "לא", "קני"]
def paragraph13 : List String := ["אמר", "רב", "נחמן", "בר", "יצחק", "אינו", "קונה", "ודינו", "כישראל", "אבל", "קונה", "ודינו", "כנכרי"]
def paragraph14 : List String := ["דתניא", "הנרצע", "והנמכר", "לנכרי", "אינו", "עובד", "לא", "את", "הבן", "ולא", "את", "הבת"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
def admissible (ordinary alternative : Bool) := !ordinary && (ordinary || alternative)

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 59).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 8).take 5 = ["למימרא", "דגר", "קני", "עבד", "עברי"] ∧
     (words.drop 14).take 5 = ["אין", "הגר", "נקנה", "בעבד", "עברי"] ∧
     (words.drop 63).take 8 = ["אינו", "קונה", "ודינו", "כישראל", "אבל", "קונה", "ודינו", "כנכרי"]) ∧
    (admissible a b = true ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b s d : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 63).take 4 = ["אינו", "קונה", "ודינו", "כישראל"] ∧
     (words.drop 67).take 4 = ["אבל", "קונה", "ודינו", "כנכרי"] ∧
     (words.drop 75).take 8 = ["אינו", "עובד", "לא", "את", "הבן", "ולא", "את", "הבת"]) ∧
    ((admissible a b = true ∧ (b = true → s = false ∧ d = false)) ↔ (a,b,s,d) = (false,true,false,false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases s <;> cases d <;> decide

end Talmud.NahmanAndTheTwoAcquisitionRules
