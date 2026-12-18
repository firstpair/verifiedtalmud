import VerifiedTalmud.Catalog
/-! 27a:1. The flags say whether she was pledged and whether she was imprisoned. The same; the story happened that way. -/
namespace Talmud.TakenAsSecurity
open Catalog

def words : List String := ["הורהנה", "אין", "נחבשה", "לא", "הוא", "הדין", "אפילו", "נחבשה", "ומעשה", "שהיה", "כך", "היה"]

abbrev needsWitnesses2524 (pledged imprisoned : Bool) : Bool := pledged || imprisoned

theorem textualCase  :
    ((words.drop 0).take 4 = ["הורהנה", "אין", "נחבשה", "לא"]) ∧
    (needsWitnesses2524 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 8 = ["הוא", "הדין", "אפילו", "נחבשה", "ומעשה", "שהיה", "כך", "היה"]) ∧
    (needsWitnesses2524 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TakenAsSecurity
