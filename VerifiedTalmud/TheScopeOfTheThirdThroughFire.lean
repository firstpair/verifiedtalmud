import VerifiedTalmud.Catalog
/-! 17a:7. Within this comparison split the middle group by the exception stated in the answer. The predicates model the two textual categories alone. -/
namespace Talmud.TheScopeOfTheThirdThroughFire
open Catalog

def words : List String := ["אמר", "מר", "ב\"ה", "אומרים", "ורב", "חסד", "מטה", "כלפי", "חסד", "והכתיב", "והבאתי", "את", "השלישית", "באש", "התם", "בפושעי", "ישראל", "בגופן"]

abbrev kindness (middle bodily : Bool) := middle && !bodily
abbrev verse (middle bodily : Bool) := middle && bodily

theorem textualCase (m b : Bool) :
    ((words.drop 6).take 3 = ["מטה", "כלפי", "חסד"] ∧
     (words.drop 14).take 4 = ["התם", "בפושעי", "ישראל", "בגופן"]) ∧
    (¬ (kindness m b = true ∧ verse m b = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

theorem consequence (m b : Bool) :
    ((words.drop 10).take 4 = ["והבאתי", "את", "השלישית", "באש"] ∧
     (words.drop 14).take 4 = ["התם", "בפושעי", "ישראל", "בגופן"]) ∧
    ((kindness m b || verse m b) = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

end Talmud.TheScopeOfTheThirdThroughFire
