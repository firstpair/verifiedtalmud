import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 64a:10. In the alternate report of Rava the distinction concerns a continuing object. Successive output supplies a replacement rather than an enlargement of the very item already present. Compare only fixed amounts. Rav Kahana reports the account of Rav’s teaching that asks whether the promised size is available. The alternative explanation credits growth of the same small gourd. Assume the smaller gourd already exists. -/
namespace Talmud.WhichIncreaseBelongsToThisGourd
open Catalog

def words : List String := ["התם", "לאו", "מיניה", "קא", "רבו", "דשקלי", "ליה", "להאי", "ואתי", "אחרינא", "בדוכתיה", "הכא", "מיניה", "קא", "רבו", "דכי", "שקלי", "ליה", "להאי", "לא", "אתי", "אחרינא", "בדוכתיה"]
def context64ap9 : List String := ["איכא", "דאמרי", "אמר", "רבא", "כיון", "דממילא", "קא", "רבו", "שפיר", "דמי", "והתניא", "כך", "וכך", "אסור"]
def context64ap4 : List String := ["אמר", "רב", "כהנא", "הוה", "יתיבנא", "בשילהי", "פרקי", "דרב", "ושמעית", "דקאמר", "קרי", "קרי", "ולא", "ידענא", "מאי", "קאמר", "בתר", "דקם", "רב", "אמרי", "להו", "מאי", "קרי", "קרי", "דקאמר", "רב"]
def context64ap5 : List String := ["אמרו", "לי", "הכי", "קאמר", "רב", "האי", "מאן", "דיהיב", "זוזי", "לגינאה", "אקרי", "וקא", "אזלי", "עשרה", "קרי", "בני", "זרתא", "וא\"ל", "יהבינא", "לך", "בני", "גרמידא", "איתנהו", "שרי", "ליתנהו", "אסור"]
def context64ap7 : List String := ["כמאן", "כי", "האי", "תנא", "דתניא", "ההולך", "לחלוב", "את", "עזיו", "ולגזוז", "את", "רחליו", "ולרדות", "את", "כוורתו", "מצאו", "חבירו", "ואמר", "לו", "מה", "שעזי", "חולבות", "מכור", "לך", "מה", "שרחלי", "גוזזות", "מכור", "לך", "מה", "שכוורתי", "רודה", "מכור", "לך", "מותר"]
def context64ap8 : List String := ["אבל", "אם", "אמר", "לו", "מה", "שעזי", "חולבות", "כך", "וכך", "מכור", "לך", "מה", "שרחלי", "גוזזות", "כך", "וכך", "מכור", "לך", "מה", "שכוורתי", "רודה", "כך", "וכך", "מכור", "לך", "אסור", "ואע\"ג", "דממילא", "קא", "רבו", "כיון", "דליתנהו", "בההיא", "שעתא", "אסור"]


def fixedQuantity (enoughNow sameItem : Bool) := enoughNow || sameItem
def growthOfOne (replacement : Bool) := !replacement

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context64ap9.drop 2).take 2 = ["אמר", "רבא"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((context64ap4.drop 0).take 3 = ["אמר", "רב", "כהנא"]) else
  if p = «rav» then decide ((context64ap5.drop 2).take 3 = ["הכי", "קאמר", "רב"]) else
  false

theorem replacement (enough : Bool) :
    (inPassage «rava» = true ∧
     (context64ap7.drop 19).take 5 = ["מה", "שעזי", "חולבות", "מכור", "לך"] ∧
     (context64ap8.drop 21).take 5 = ["כך", "וכך", "מכור", "לך", "אסור"] ∧
     (words.drop 0).take 11 = ["התם", "לאו", "מיניה", "קא", "רבו", "דשקלי", "ליה", "להאי", "ואתי", "אחרינא", "בדוכתיה"]) ∧
    (fixedQuantity enough (growthOfOne true) ≠ fixedQuantity enough (growthOfOne false) ↔ enough = false) := by
  refine ⟨by decide, ?_⟩
  cases enough <;> decide

theorem gourd (enough : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 12 = ["הכא", "מיניה", "קא", "רבו", "דכי", "שקלי", "ליה", "להאי", "לא", "אתי", "אחרינא", "בדוכתיה"]) ∧
    (fixedQuantity enough true = true ∧ (fixedQuantity enough true ≠ enough ↔ enough = false)) := by
  refine ⟨by decide, ?_⟩
  cases enough <;> decide

end Talmud.WhichIncreaseBelongsToThisGourd
