import VerifiedTalmud.Catalog
/-! 25a:18–19. In the proposed explanation, confidence in one’s own play can undermine a final commitment to pay. It need not imply confidence in controlling a bird. The reverse challenge takes skill at inducing the pigeon to respond as the independent reason for overconfidence. Each example can therefore be needed in the argument. -/
namespace Talmud.TwoKindsOfConfidenceInAWager
open Catalog

def paragraph18 : List String := ["תנא", "תולה", "בדעת", "עצמו", "ותנא", "תולה", "בדעת", "יונו"]
def paragraph19 : List String := ["וצריכא", "דאי", "תנא", "תולה", "בדעת", "עצמו", "התם", "הוא", "דלא", "גמר", "ומקני", "דאמר"]

def words : List String := paragraph18 ++ paragraph19
def context25ap16 : List String := ["ומאן", "דאמר", "ארא", "מאי", "טעמא", "לא", "אמר", "אי", "תקדמיה", "יונך", "ליון", "אמר", "לך", "היינו", "משחק", "בקוביא"]
def context25bp1 : List String := ["קים", "לי", "בנפשאי", "דידענא", "טפי", "אבל", "תולה", "בדעת", "יונו", "אימא", "לא"]
def context25bp2 : List String := ["ואי", "תנא", "תולה", "בדעת", "יונו", "דאמר", "בנקשא", "תליא", "מילתא", "ואנא", "ידענא", "לנקושי", "טפי", "אבל", "תולה", "בדעת", "עצמו", "אימא", "לא", "צריכא"]
def reservation (bird selfSkill coaxing : Bool) := if bird then coaxing else selfSkill

theorem textualCase (s c : Bool) :
    ((words.drop 0).take 8 = ["תנא", "תולה", "בדעת", "עצמו", "ותנא", "תולה", "בדעת", "יונו"] ∧
     (words.drop 9).take 10 = ["דאי", "תנא", "תולה", "בדעת", "עצמו", "התם", "הוא", "דלא", "גמר", "ומקני"]) ∧
    (((context25ap16.drop 13).take 3 = ["היינו", "משחק", "בקוביא"] ∧ (context25bp1.drop 0).take 5 = ["קים", "לי", "בנפשאי", "דידענא", "טפי"]) ∧ ((reservation false s c = true ∧ reservation true s c = false) ↔ s = true ∧ c = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (s c : Bool) :
    ((words.drop 8).take 6 = ["וצריכא", "דאי", "תנא", "תולה", "בדעת", "עצמו"]) ∧
    (((context25ap16.drop 13).take 3 = ["היינו", "משחק", "בקוביא"] ∧ (context25bp2.drop 6).take 7 = ["בנקשא", "תליא", "מילתא", "ואנא", "ידענא", "לנקושי", "טפי"]) ∧ ((reservation true s c = true ∧ reservation false s c = false) ↔ c = true ∧ s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.TwoKindsOfConfidenceInAWager
