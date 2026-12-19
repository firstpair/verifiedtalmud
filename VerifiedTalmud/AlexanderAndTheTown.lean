import VerifiedTalmud.Catalog
/-! 32a:14. The opening on 31b:15 names Alexander. The women argue that victory would earn him a reputation for killing women. Defeat would reverse the public description. The two possible outcomes in their argument produce distinct reports. -/
namespace Talmud.AlexanderAndTheTown
open Catalog

def words : List String := ["עבד", "הכי", "ואזל", "מטא", "לההוא", "מחוזא", "דכוליה", "נשי", "בעי", "למיעבד", "קרבא", "בהדייהו", "אמרו", "ליה", "אי", "קטלת", "לן", "יאמרו", "נשי", "קטל", "אי", "קטילנא", "לך", "יאמרו", "מלכא", "דקטלוהו", "נשי", "אמר", "להן", "אייתו", "לי", "נהמא", "אייתו", "ליה", "נהמא", "דדהבא", "אפתורא", "דדהבא"]

def context31bp15 : List String := ["עשרה", "דברים", "שאל", "אלכסנדרוס", "מוקדון", "את", "זקני", "הנגב", "אמר", "להן"]
inductive Outcome where
  | wins | loses
  deriving DecidableEq
inductive Report where
  | killedWomen | killedByWomen
  deriving DecidableEq
def report : Outcome → Report
  | .wins => .killedWomen
  | .loses => .killedByWomen
def inPassage (p : Person) : Bool :=
  if p = «alexander» then decide ((context31bp15.drop 3).take 2 = ["אלכסנדרוס", "מוקדון"]) else
  false

theorem textualCase  :
    (inPassage «alexander» = true ∧
     (words.drop 14).take 6 = ["אי", "קטלת", "לן", "יאמרו", "נשי", "קטל"]) ∧
    (report .wins = .killedWomen) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Outcome) :
    (inPassage «alexander» = true ∧
     (words.drop 20).take 7 = ["אי", "קטילנא", "לך", "יאמרו", "מלכא", "דקטלוהו", "נשי"]) ∧
    (report o = .killedByWomen ↔ o = .loses) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AlexanderAndTheTown
