import VerifiedTalmud.Catalog
/-! 12a:14–15. Model the proposed construction of the last clause by requiring both the direction and sufficient earnings. Assume the direction has been given. Count only the minimum additional amount needed to reach the stated sufficiency condition. -/
namespace Talmud.TheEarningsQualificationInTheLastClause
open Catalog

def paragraph14 : List String := ["לעולם", "דאמר", "ליה", "ואשה", "בדלא", "ספקה"]
def paragraph15 : List String := ["והא", "מדקתני", "סיפא", "ואם", "אמר", "לה", "צאי", "מעשה", "ידיך", "במזונותיך", "רשאי", "מכלל", "דרישא", "דלא", "אמר", "לה", "ה\"ק", "ואם", "מספקת", "ואמר", "לה", "צאי", "מעשה", "ידיך", "במזונותיך", "רשאי"]

def words : List String := paragraph14 ++ paragraph15
abbrev suffices113 (said : Bool) (earnings needs : Nat) := said = true ∧ needs ≤ earnings

theorem textualCase (e n : Nat) :
    ((words.drop 3).take 3 = ["ואשה", "בדלא", "ספקה"] ∧
     (words.drop 23).take 9 = ["ואם", "מספקת", "ואמר", "לה", "צאי", "מעשה", "ידיך", "במזונותיך", "רשאי"]) ∧
    (¬ suffices113 true e n ↔ e < n) := by
  refine ⟨by decide, ?_⟩
  simp [suffices113]

theorem consequence (e a n : Nat) :
    ((words.drop 23).take 4 = ["ואם", "מספקת", "ואמר", "לה"] ∧
     (words.drop 30).take 2 = ["במזונותיך", "רשאי"]) ∧
    (suffices113 true (e + a) n ↔ n - e ≤ a) := by
  refine ⟨by decide, ?_⟩
  simp [suffices113]; omega

end Talmud.TheEarningsQualificationInTheLastClause
