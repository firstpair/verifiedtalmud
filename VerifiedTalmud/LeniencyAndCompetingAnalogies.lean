import VerifiedTalmud.Catalog
/-! 53a:11–13. Rank the candidate sanctions by severity. In the absence of a more specific ground, the ordering of the precedents cannot change the milder result. Suppose the generic phrase is the sole basis and both analogies remain available. A stricter classification then conflicts with the rule, which is the objection raised here. -/
namespace Talmud.LeniencyAndCompetingAnalogies
open Catalog

def paragraph11 : List String := ["ואלא", "מכה", "אביו", "ואמו", "קא", "קשיא", "ליה", "למיתי", "ולמיגמר", "מאוב", "וידעוני"]
def paragraph12 : List String := ["עד", "דגמרי", "מאוב", "וידעוני", "ליגמרו", "מאשת", "איש", "דאי", "אתה", "רשאי", "למושכה", "להחמיר", "עליה", "אלא", "להקל", "עליה"]
def paragraph13 : List String := ["אמר", "ליה", "שאר", "הנסקלין", "גופייהו", "קא", "קשיא", "ליה", "דאי", "במות", "יומת", "גמרי", "עד", "דגמרי", "מאוב", "וידעוני", "ליגמרו", "מאשת", "איש:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev choice142 (a b : Nat) := min a b

theorem textualCase (a b : Nat) :
    ((words.drop 0).take 7 = ["ואלא", "מכה", "אביו", "ואמו", "קא", "קשיא", "ליה"] ∧
     (words.drop 18).take 9 = ["דאי", "אתה", "רשאי", "למושכה", "להחמיר", "עליה", "אלא", "להקל", "עליה"]) ∧
    (a < b → choice142 a b = a ∧ choice142 b a = a) := by
  refine ⟨by decide, ?_⟩
  unfold choice142; omega

theorem consequence (a b : Nat) :
    ((words.drop 29).take 6 = ["שאר", "הנסקלין", "גופייהו", "קא", "קשיא", "ליה"] ∧
     (words.drop 35).take 4 = ["דאי", "במות", "יומת", "גמרי"] ∧
     (words.drop 43).take 3 = ["ליגמרו", "מאשת", "איש:"]) ∧
    (a ≤ b → choice142 a b = b → a = b) := by
  refine ⟨by decide, ?_⟩
  unfold choice142; omega

end Talmud.LeniencyAndCompetingAnalogies
