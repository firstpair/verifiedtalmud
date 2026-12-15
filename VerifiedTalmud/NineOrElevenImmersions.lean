import VerifiedTalmud.Catalog
/-! 69a:15–16. She is immersed nine times. Seven for the days of nidda and two for ziva make nine; if she saw at twilight, the doubt about the day adds two more, making eleven. -/
namespace Talmud.NineOrElevenImmersions
open Catalog

def paragraph15 : List String := ["ומנא", "תימרא", "דלרבנן", "לא", "בעינן", "ספורין", "לפנינו", "דתנן", "טועה", "שאמרה", "יום", "אחד", "טמא", "ראיתי", "מטבילין", "אותה", "ט'", "טבילות"]
def paragraph16 : List String := ["ז'", "לנדה", "ותרי", "לזיבה", "בין", "השמשות", "טמא", "ראיתי", "מטבילין", "אותה", "י\"א", "טבילות"]

def words : List String := paragraph15 ++ paragraph16
abbrev immersions (niddaDays zivaDays : Nat) : Nat := niddaDays + zivaDays

theorem textualCase  :
    ((words.drop 8).take 10 = ["טועה", "שאמרה", "יום", "אחד", "טמא", "ראיתי", "מטבילין", "אותה", "ט'", "טבילות"]) ∧
    (immersions 7 2 = 9) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 12 = ["ז'", "לנדה", "ותרי", "לזיבה", "בין", "השמשות", "טמא", "ראיתי", "מטבילין", "אותה", "י\"א", "טבילות"]) ∧
    (immersions 7 2 = 9 ∧ immersions 7 2 + 2 = 11) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NineOrElevenImmersions
