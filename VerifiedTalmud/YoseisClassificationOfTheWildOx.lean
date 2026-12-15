import VerifiedTalmud.Catalog
/-! 25b:9–10. The proposed example for luring requires a lureable animal classified as domestic. Assume the stated behavior of the wild ox. Yosei excludes the wild ox from the domestic category. Ordinary racing already has a domestic example independent of that animal. -/
namespace Talmud.YoseisClassificationOfTheWildOx
open Catalog

def paragraph9 : List String := ["קתני", "מיהת", "בהמה", "בשלמא", "למאן", "דאמר", "אי", "תקדמיה", "יונך", "ליון", "היינו", "דמשכחת", "לה", "בהמה", "אלא", "למ\"ד", "ארא", "בהמה", "בת", "הכי", "היא"]
def paragraph10 : List String := ["אין", "בשור", "הבר", "וכמאן", "דאמר", "שור", "הבר", "מין", "בהמה", "הוא", "דתנן", "שור", "הבר", "מין", "בהמה", "הוא", "רבי", "יוסי", "אומר", "מין", "חיה"]

def words : List String := paragraph9 ++ paragraph10
abbrev dissenter := «rabbi-yose-b-chalafta»
abbrev exampleWorks (racing domestic : Bool) := racing || domestic

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 37).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 3 = ["קתני", "מיהת", "בהמה"] ∧
     (words.drop 21).take 10 = ["אין", "בשור", "הבר", "וכמאן", "דאמר", "שור", "הבר", "מין", "בהמה", "הוא"]) ∧
    (exampleWorks false true = true ∧ exampleWorks false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 37).take 5 = ["רבי", "יוסי", "אומר", "מין", "חיה"]) ∧
    (dissenter = «rabbi-yose-b-chalafta» ∧ (exampleWorks r true ≠ exampleWorks r false ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.YoseisClassificationOfTheWildOx
