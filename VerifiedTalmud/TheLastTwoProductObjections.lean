import VerifiedTalmud.Catalog
import VerifiedTalmud.FiveTestsOfTheProductRule
/-! 115a:8, 115a:9. Reuse the last entries of the mnemonic. In the fourth challenge, restricting the exclusion to offerings preserves ordinary use, just as in the preceding comparison to mixed animals. Model this as an exception to the proposed product rule. The command to release the mother would create the stated stumbling block if the released bird remained forbidden. Under a fixed release, avoiding that consequence requires an exception to the general inference. -/
namespace Talmud.TheLastTwoProductObjections
open Catalog

def paragraph8 : List String := ["אותו", "ואת", "בנו", "ליתסר", "מדאסר", "רחמנא", "מחוסר", "זמן", "לגבוה", "מכלל", "דלהדיוט", "שרי"]
def paragraph9 : List String := ["שילוח", "הקן", "ליתסר", "לא", "אמרה", "תורה", "שלח", "לתקלה"]
def context114bp15 : List String := ["(סימן", "שבת", "חורש", "וכלאי", "זרעים", "אותו", "ואת", "בנו", "ושילוח", "הקן):"]
def context115ap7 : List String := ["וכלאי", "בהמה", "גופייהו", "מנא", "לן", "מדאסר", "רחמנא", "כלאים", "לגבוה", "מכלל", "דלהדיוט", "שרי"]
def context114bp9 : List String := ["אמר", "רב", "אשי", "מנין", "לבשר", "בחלב", "שאסור", "באכילה", "שנאמר", "(דברים", "יד,", "ג)", "לא", "תאכל", "כל", "תועבה", "כל", "שתעבתי", "לך", "הרי", "הוא", "בבל", "תאכל"]
def words : List String := paragraph8 ++ paragraph9

open FiveTestsOfTheProductRule FiveTestsOfTheProductRule.Challenge
def obstacle (release prohibited : Bool) := release && prohibited

theorem lastPair :
    ((context114bp15.drop 5).take 5 = ["אותו", "ואת", "בנו", "ושילוח", "הקן):"] ∧
     (context115ap7.drop 5).take 7 = ["מדאסר", "רחמנא", "כלאים", "לגבוה", "מכלל", "דלהדיוט", "שרי"] ∧
     (words.drop 4).take 8 = ["מדאסר", "רחמנא", "מחוסר", "זמן", "לגבוה", "מכלל", "דלהדיוט", "שרי"]) ∧
    ((topics.zip openings).drop 3 = [(pair,8),(nest,9)] ∧ barred true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem release (e : Bool) :
    ((context114bp15.drop 5).take 5 = ["אותו", "ואת", "בנו", "ושילוח", "הקן):"] ∧
     (context114bp9.drop 16).take 7 = ["כל", "שתעבתי", "לך", "הרי", "הוא", "בבל", "תאכל"] ∧
     (words.drop 15).take 5 = ["לא", "אמרה", "תורה", "שלח", "לתקלה"]) ∧
    (obstacle true (barred true e) = false ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheLastTwoProductObjections
