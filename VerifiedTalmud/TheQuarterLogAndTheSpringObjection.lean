import VerifiedTalmud.Catalog
/-! 13b:1–2. Measure in fine units. The severe category reaches every positive amount, including amounts below the quarter-log threshold for liquid impurity. Let one unit be less than a quarter-log. Applying the spring rule would include that unit although the reported liquid threshold excludes it. -/
namespace Talmud.TheQuarterLogAndTheSpringObjection
open Catalog

def paragraph1 : List String := ["וחלב", "אשה", "מטמאין", "טומאת", "משקין", "ברביעית", "רוקו", "זובו", "ומימי", "רגליו", "מטמאין", "טומאה", "חמורה", "בכל", "שהוא"]
def paragraph2 : List String := ["ואי", "אמרת", "מקום", "חלב", "מעיין", "חלב", "נמי", "נטמא", "טומאה", "חמורה", "בכל", "שהוא", "כזובו", "ורוקו", "אלא", "שמע", "מינה", "מקום", "חלב", "אשה", "לאו", "מעיין", "הוא"]

def words : List String := paragraph1 ++ paragraph2
abbrev liquid171 (amount quarter : Nat) := quarter ≤ amount
abbrev severe171 (amount : Nat) := 0 < amount

theorem textualCase (a q : Nat) :
    ((words.drop 0).take 6 = ["וחלב", "אשה", "מטמאין", "טומאת", "משקין", "ברביעית"] ∧
     (words.drop 10).take 5 = ["מטמאין", "טומאה", "חמורה", "בכל", "שהוא"]) ∧
    ((severe171 a ∧ ¬ liquid171 a q) ↔ 0 < a ∧ a < q) := by
  refine ⟨by decide, ?_⟩
  unfold severe171 liquid171
  omega

theorem consequence (q : Nat) :
    ((words.drop 20).take 7 = ["חלב", "נמי", "נטמא", "טומאה", "חמורה", "בכל", "שהוא"] ∧
     (words.drop 29).take 9 = ["אלא", "שמע", "מינה", "מקום", "חלב", "אשה", "לאו", "מעיין", "הוא"]) ∧
    (1 < q → severe171 1 ∧ ¬ liquid171 1 q) := by
  refine ⟨by decide, ?_⟩
  unfold severe171 liquid171
  omega

end Talmud.TheQuarterLogAndTheSpringObjection
