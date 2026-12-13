import VerifiedTalmud.Catalog
/-! 6a:4. The two requests in the baraita conflict with obligations binding both generations. -/
namespace Talmud.ParentalRequestsAndDuty
open Catalog

def words : List String := ["דתניא", "יכול", "אמר", "לו", "אביו", "היטמא", "או", "שאמר", "לו", "אל", "תחזיר", "יכול", "ישמע", "לו", "ת\"ל", "(ויקרא", "יט,", "ג)", "איש", "אמו", "ואביו", "תיראו", "ואת", "שבתותי", "תשמורו", "כולכם", "חייבין", "בכבודי"]

inductive Request where | impurity | keepLostItem
def follow (parent duty : Bool) := parent && !duty
def conflicts : Request → Bool
  | .impurity | .keepLostItem => true

theorem examples (r : Request) :
    ((words.drop 2).take 4 = ["אמר", "לו", "אביו", "היטמא"] ∧
     (words.drop 9).take 2 = ["אל", "תחזיר"]) ∧
    (follow true (conflicts r) = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem shared (p : Bool) :
    ((words.drop 25).take 3 = ["כולכם", "חייבין", "בכבודי"]) ∧
    (follow p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ParentalRequestsAndDuty
