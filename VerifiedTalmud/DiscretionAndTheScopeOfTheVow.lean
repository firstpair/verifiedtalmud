import VerifiedTalmud.Catalog
/-! 84b:7–8. Test the first inference under the hypothesis that only valuable discretion confers benefit. Hold entitlement fixed. In the general vow everyone is covered. In the specific vow the named recipients are covered and the others are outside it. The contradiction motivates further discussion. -/
namespace Talmud.DiscretionAndTheScopeOfTheVow
open Catalog

def paragraph7 : List String := ["כהנים", "ולוים", "נהנין", "לי", "יטלו", "כו'", "אלמא", "טובת", "הנאה", "אינה", "ממון"]
def paragraph8 : List String := ["אימא", "סיפא", "כהנים", "אלו", "ולוים", "אלו", "נהנין", "לי", "יטלו", "אחרים", "אבל", "להני", "לא", "אלמא", "טובת", "הנאה", "ממון"]

def words : List String := paragraph7 ++ paragraph8
abbrev takes1968 (valuable covered : Bool) := !(valuable && covered)

theorem textualCase (v : Bool) :
    ((words.drop 0).take 11 = ["כהנים", "ולוים", "נהנין", "לי", "יטלו", "כו'", "אלמא", "טובת", "הנאה", "אינה", "ממון"]) ∧
    (takes1968 v true = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v c : Bool) :
    ((words.drop 19).take 9 = ["יטלו", "אחרים", "אבל", "להני", "לא", "אלמא", "טובת", "הנאה", "ממון"]) ∧
    (¬ (takes1968 v true = true ∧ takes1968 v false = true ∧ takes1968 v c = false)) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases c <;> decide

end Talmud.DiscretionAndTheScopeOfTheVow
