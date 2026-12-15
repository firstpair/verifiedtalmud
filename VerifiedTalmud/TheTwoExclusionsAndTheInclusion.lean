import VerifiedTalmud.Catalog
/-! 46a:6. Model an exclusion as reversing the target’s prior inclusion, under the interpretive rule stated here. This encodes the stated hermeneutic convention for this target only. Each of the two formulations repeats the exclusion term twice. -/
namespace Talmud.TheTwoExclusionsAndTheInclusion
open Catalog

def words : List String := ["דאמר", "קרא", "וכי", "יהיה", "באיש", "חטא", "איש", "ולא", "בן", "חטא", "מי", "שעל", "חטאו", "נהרג", "יצא", "בן", "סורר", "ומורה", "שעל", "שום", "סופו", "נהרג", "הוי", "מיעוט", "אחר", "מיעוט", "ואין", "מיעוט", "אחר", "מיעוט", "אלא", "לרבות:"]

abbrev exclusion64 (included : Bool) := !included
abbrev markers64 := words.count "מיעוט"

theorem textualCase (b : Bool) :
    ((words.drop 6).take 3 = ["איש", "ולא", "בן"] ∧
     (words.drop 14).take 8 = ["יצא", "בן", "סורר", "ומורה", "שעל", "שום", "סופו", "נהרג"]) ∧
    (exclusion64 b ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 22).take 10 = ["הוי", "מיעוט", "אחר", "מיעוט", "ואין", "מיעוט", "אחר", "מיעוט", "אלא", "לרבות:"]) ∧
    (exclusion64 (exclusion64 b) = b ∧ markers64 = 4) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheTwoExclusionsAndTheInclusion
