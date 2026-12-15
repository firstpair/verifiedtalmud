import VerifiedTalmud.Catalog
/-! 8b:14–16. The first flag says the second buyer bought intermediate land, the second that he left similar intermediate land with the first buyer. Reuven, Shimon and Levi are placeholder names, not people. The creditor may collect from either buyer only where the second bought intermediate land; superior and inferior land is not his to collect. Then the second buyer can say: I left you a place to collect from, and the creditor cannot take from him. -/
namespace Talmud.CreditorChoosesBetweenBuyers
open Catalog

def paragraph14 : List String := ["אמר", "רבא", "ראובן", "שמכר", "כל", "שדותיו", "לשמעון", "והלך", "שמעון", "ומכר", "שדה", "אחת", "ללוי", "ובא", "ב\"ח", "דראובן", "רצה", "מזה", "גובה", "רצה", "מזה", "גובה", "ולא", "אמרן", "אלא", "דזבן", "בינונית"]
def paragraph15 : List String := ["אבל", "זבן", "עידית", "וזיבורית", "לא", "דא\"ל", "להכי", "דייקי", "וזבני", "עידית", "וזיבורית", "ארעא", "דלא", "חזיא", "לך"]
def paragraph16 : List String := ["ואפילו", "זבן", "בינונית", "נמי", "לא", "אמרן", "אלא", "דלא", "שייר", "בינונית", "דכוותיה", "דלא", "מצי", "א\"ל", "הנחתי", "לך", "מקום", "לגבי", "שמעון", "אבל", "שייר", "בינונית", "דכוותיה", "גבי", "שמעון", "לא", "גבי", "מיניה", "דמצי", "א\"ל", "הנחתי", "לך", "מקום", "לגבות", "ממנו"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev fromSecondBuyer (boughtIntermediate leftSimilar : Bool) : Bool := boughtIntermediate && !leftSimilar

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 6 = ["רצה", "מזה", "גובה", "רצה", "מזה", "גובה"]) ∧
    (fromSecondBuyer b false = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 72).take 5 = ["הנחתי", "לך", "מקום", "לגבות", "ממנו"]) ∧
    (fromSecondBuyer b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CreditorChoosesBetweenBuyers
