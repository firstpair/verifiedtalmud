import VerifiedTalmud.Catalog
/-! 19b:23. The question is answered on 20a. Contrast a rule confined to indispensable rites with one including the burning of portions. Both proposed scopes already require prior sanctification of hands and feet for such a rite. -/
namespace Talmud.TheQuestionAboutCausingSmoke
open Catalog

def words : List String := ["(שמות", "ל,", "כ)", "להקטיר", "אשה", "למה", "לי"]

abbrev requires496 (expanded indispensable : Bool) := expanded || indispensable

theorem textualCase (i : Bool) :
    ((words.drop 3).take 4 = ["להקטיר", "אשה", "למה", "לי"]) ∧
    (requires496 true i ≠ requires496 false i ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    ((words.drop 3).take 4 = ["להקטיר", "אשה", "למה", "לי"]) ∧
    (requires496 true true = true ∧ requires496 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheQuestionAboutCausingSmoke
