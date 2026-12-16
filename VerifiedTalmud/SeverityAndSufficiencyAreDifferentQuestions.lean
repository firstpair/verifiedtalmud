import VerifiedTalmud.Catalog
/-! 3b:19–20. Fix vain utterance in both cases. In the clarified objection, causing another person pain adds a second wrong. As a countermodel only, suppose a single sanction suffices for one wrong. Greater severity then fails to imply sufficiency for atonement. -/
namespace Talmud.SeverityAndSufficiencyAreDifferentQuestions
open Catalog

def paragraph19 : List String := ["אלא", "למאי", "אתא", "למקלל", "את", "חבירו", "בשם", "ואימא", "למוציא", "שם", "שמים", "לבטלה", "מי", "גרע", "מקלל", "את", "חבירו", "בשם", "ממוציא", "שם", "שמים", "לבטלה"]
def paragraph20 : List String := ["אנן", "הכי", "קא", "קשיא", "לן", "אימא", "מוציא", "שם", "שמים", "לבטלה", "תיסגי", "ליה", "במלקות", "אבל", "מקלל", "חבירו", "בשם", "כיון", "דקעביד", "תרתי", "דקא", "מפיק", "שם", "שמים", "לבטלה", "וקמצער", "ליה", "לחבריה", "לא", "תיסגי", "ליה", "במלקות"]

def words : List String := paragraph19 ++ paragraph20
abbrev wrongs303 (pain : Bool) := if pain then 2 else 1
abbrev enough303 (pain : Bool) := wrongs303 pain ≤ 1

theorem textualCase  :
    ((words.drop 12).take 10 = ["מי", "גרע", "מקלל", "את", "חבירו", "בשם", "ממוציא", "שם", "שמים", "לבטלה"]) ∧
    (wrongs303 false = 1 ∧ wrongs303 true = 2 ∧ wrongs303 false < wrongs303 true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 39).take 3 = ["כיון", "דקעביד", "תרתי"] ∧
     (words.drop 47).take 7 = ["וקמצער", "ליה", "לחבריה", "לא", "תיסגי", "ליה", "במלקות"]) ∧
    (enough303 p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SeverityAndSufficiencyAreDifferentQuestions
