import VerifiedTalmud.Catalog
/-! 11a:6–7. The first flag says the woman is liable to flogging, the second that the person in question is the man. If she is flogged, he brings his guilt offering; if not, he does not. Same flags. The verse writes “he shall bring his guilt offering”, so she is flogged but brings no offering. -/
namespace Talmud.HerFloggingAndHisGuiltOffering
open Catalog

def paragraph6 : List String := ["מכדי", "עד", "הכא", "באיש", "קא", "משתעי", "קרא", "נכתוב", "והביא", "את", "אשמו", "לה'", "ולבסוף", "לכתוב", "בקורת", "תהיה", "אמאי", "כתב", "רחמנא", "ברישא", "בקורת", "תהיה", "ולבסוף", "כתב", "והביא", "את", "אשמו", "לה'", "ה\"ק", "אם", "בקורת", "תהיה", "היא", "והביא", "את", "אשמו", "לה'", "ואם", "לא", "תהיה", "בקורת", "לא", "יביא", "הוא", "את", "אשמו"]
def paragraph7 : List String := ["אימא", "הוא", "מעטיה", "קרא", "אבל", "היא", "תילקי", "ותיתי", "קרבן", "והביא", "את", "אשמו", "לה'", "כתיב"]

def words : List String := paragraph6 ++ paragraph7
abbrev bringsOffering (sheFlogged isMan : Bool) : Bool := isMan && sheFlogged

theorem textualCase (f : Bool) :
    ((words.drop 29).take 7 = ["אם", "בקורת", "תהיה", "היא", "והביא", "את", "אשמו"]) ∧
    (bringsOffering f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 50).take 5 = ["אבל", "היא", "תילקי", "ותיתי", "קרבן"]) ∧
    (bringsOffering f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HerFloggingAndHisGuiltOffering
