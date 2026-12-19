import VerifiedTalmud.Catalog
/-! 64a:7. For milk, wool or honey sold as whatever is produced, the promise tracks actual output. A fixed quantity can instead create a shortfall for the seller. The comparison with Rav’s gourds uses the case where the promised quantity is absent when paid for. Natural growth alone does not remove the distinction. -/
namespace Talmud.UncertainYieldAndTheQuantityPromise
open Catalog

def words : List String := ["כמאן", "כי", "האי", "תנא", "דתניא", "ההולך", "לחלוב", "את", "עזיו", "ולגזוז", "את", "רחליו", "ולרדות", "את", "כוורתו", "מצאו", "חבירו", "ואמר", "לו", "מה", "שעזי", "חולבות", "מכור", "לך", "מה", "שרחלי", "גוזזות", "מכור", "לך", "מה", "שכוורתי", "רודה", "מכור", "לך", "מותר"]

def context64ap5 : List String := ["אמרו", "לי", "הכי", "קאמר", "רב", "האי", "מאן", "דיהיב", "זוזי", "לגינאה", "אקרי", "וקא", "אזלי", "עשרה", "קרי", "בני", "זרתא", "וא\"ל", "יהבינא", "לך", "בני", "גרמידא", "איתנהו", "שרי", "ליתנהו", "אסור"]
def context64ap8 : List String := ["אבל", "אם", "אמר", "לו", "מה", "שעזי", "חולבות", "כך", "וכך", "מכור", "לך", "מה", "שרחלי", "גוזזות", "כך", "וכך", "מכור", "לך", "מה", "שכוורתי", "רודה", "כך", "וכך", "מכור", "לך", "אסור", "ואע\"ג", "דממילא", "קא", "רבו", "כיון", "דליתנהו", "בההיא", "שעתא", "אסור"]
def allowed (fixed available : Bool) := !fixed || available
def shortfall (promised actual : Nat) := promised - actual
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context64ap5.drop 2).take 3 = ["הכי", "קאמר", "רב"]) else
  false

theorem textualCase (n fixed : Nat) :
    ((words.drop 19).take 5 = ["מה", "שעזי", "חולבות", "מכור", "לך"] ∧
     (words.drop 24).take 5 = ["מה", "שרחלי", "גוזזות", "מכור", "לך"] ∧
     (words.drop 29).take 6 = ["מה", "שכוורתי", "רודה", "מכור", "לך", "מותר"]) ∧
    (shortfall n n = 0 ∧ (shortfall fixed n > 0 ↔ n < fixed)) := by
  refine ⟨by decide, ?_⟩
  unfold shortfall
  omega

theorem consequence (available : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 5).take 10 = ["ההולך", "לחלוב", "את", "עזיו", "ולגזוז", "את", "רחליו", "ולרדות", "את", "כוורתו"] ∧
     (words.drop 19).take 5 = ["מה", "שעזי", "חולבות", "מכור", "לך"]) ∧
    (((context64ap5.drop 22).take 4 = ["איתנהו", "שרי", "ליתנהו", "אסור"] ∧ (context64ap8.drop 21).take 5 = ["כך", "וכך", "מכור", "לך", "אסור"] ∧ (context64ap8.drop 26).take 9 = ["ואע\"ג", "דממילא", "קא", "רבו", "כיון", "דליתנהו", "בההיא", "שעתא", "אסור"]) ∧ (allowed false available ≠ allowed true available ↔ available = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases available <;> decide

end Talmud.UncertainYieldAndTheQuantityPromise
