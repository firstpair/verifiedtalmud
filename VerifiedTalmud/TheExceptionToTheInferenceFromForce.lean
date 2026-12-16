import VerifiedTalmud.Catalog
/-! 51b:14. The predicate concerns whether the marriage may continue under the rule being interpreted. Force distinguishes the two outcomes in the ordinary case. The exception concerns the wife of a priest. This models the historical marital classification and assigns no blame to a victim. -/
namespace Talmud.TheExceptionToTheInferenceFromForce
open Catalog

def words : List String := ["תניא", "אידך", "והיא", "לא", "נתפשה", "אסורה", "הא", "נתפשה", "מותרת", "ויש", "לך", "אחרת", "שאע\"פ", "שנתפשה", "אסורה", "ואיזו", "זו", "אשת", "כהן"]

abbrev permitted651 (forced priest : Bool) := forced && !priest

theorem textualCase (f : Bool) :
    ((words.drop 2).take 7 = ["והיא", "לא", "נתפשה", "אסורה", "הא", "נתפשה", "מותרת"]) ∧
    (permitted651 f false = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 9).take 10 = ["ויש", "לך", "אחרת", "שאע\"פ", "שנתפשה", "אסורה", "ואיזו", "זו", "אשת", "כהן"]) ∧
    (permitted651 f true ≠ permitted651 f false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheExceptionToTheInferenceFromForce
