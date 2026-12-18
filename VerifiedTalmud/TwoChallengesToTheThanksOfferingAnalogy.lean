import VerifiedTalmud.Catalog
/-! 5b:1–3. Track whether a proposed distinguishing feature is present in both the thanks offering and the other examples. The bread requirement is peculiar to the first example here. The question begins with the proposal at Zevachim 5a:17. All the source offerings can come by vow or gift. Compare that common feature with the target. This tests the objection to the inference, leaving the independent ruling open. -/
namespace Talmud.TwoChallengesToTheThanksOfferingAnalogy
open Catalog

def paragraph1 : List String := ["מה", "לתודה", "שכן", "טעונה", "לחם"]
def paragraph2 : List String := ["עולה", "ושלמים", "יוכיחו", "וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שהן", "קדשים", "ושחטן", "שלא", "לשמן", "כשר", "ואינו", "מרצה", "אף", "אני", "אביא", "אשם", "שהוא", "קדש", "ושחטו", "שלא", "לשמו", "כשר", "ואינו", "מרצה"]
def paragraph3 : List String := ["מה", "להצד", "השוה", "שבהן", "שהן", "באין", "בנדר", "ובנדבה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev common1898 (thanks other : Bool) := thanks && other

theorem textualCase (x : Bool) :
    ((words.drop 0).take 5 = ["מה", "לתודה", "שכן", "טעונה", "לחם"] ∧
     (words.drop 5).take 3 = ["עולה", "ושלמים", "יוכיחו"]) ∧
    ((common1898 true x = false ↔ x = false) ∧ common1898 true false = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (a b c : Bool) :
    ((words.drop 31).take 4 = ["אף", "אני", "אביא", "אשם"] ∧
     (words.drop 43).take 8 = ["מה", "להצד", "השוה", "שבהן", "שהן", "באין", "בנדר", "ובנדבה"]) ∧
    ((common1898 a b = true ∧ c = false) ↔ a = true ∧ b = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.TwoChallengesToTheThanksOfferingAnalogy
