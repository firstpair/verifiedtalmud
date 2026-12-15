import VerifiedTalmud.Catalog
/-! 4b:3–5. Represent the two answers as alternative explanations of the unusual emphasis, without quantifying a penalty. The second answer asserts obligation against an optional reading. Compare the available explanations when it is omitted. -/
namespace Talmud.TwoExplanationsOfTheEveningWarning
open Catalog

def paragraph3 : List String := ["וכל", "העובר", "על", "דברי", "חכמים", "חייב", "מיתה"]
def paragraph4 : List String := ["מאי", "שנא", "בכל", "דוכתא", "דלא", "קתני", "חייב", "מיתה", "ומאי", "שנא", "הכא", "דקתני", "חייב", "מיתה"]
def paragraph5 : List String := ["איבעית", "אימא", "משום", "דאיכא", "אונס", "שינה", "ואיבע\"א", "לאפוקי", "ממאן", "דאמר", "תפלת", "ערבית", "רשות", "קמ\"ל", "דחובה:"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev rationale (sleep disputed : Bool) := sleep || disputed

theorem textualCase (d : Bool) :
    ((words.drop 15).take 6 = ["ומאי", "שנא", "הכא", "דקתני", "חייב", "מיתה"] ∧
     (words.drop 21).take 6 = ["איבעית", "אימא", "משום", "דאיכא", "אונס", "שינה"]) ∧
    (rationale true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s d : Bool) :
    ((words.drop 27).take 9 = ["ואיבע\"א", "לאפוקי", "ממאן", "דאמר", "תפלת", "ערבית", "רשות", "קמ\"ל", "דחובה:"]) ∧
    (rationale s d ≠ rationale s false ↔ s = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.TwoExplanationsOfTheEveningWarning
