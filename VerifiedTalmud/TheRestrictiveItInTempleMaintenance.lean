import VerifiedTalmud.Catalog
/-! 7b:4. Fix the maintenance destination. An unblemished animal is excluded under the baraita’s contrast with the blemished animal. Limit the model to the positive command derived here. It says nothing about other possible defects in a consecration. -/
namespace Talmud.TheRestrictiveItInTempleMaintenance
open Catalog

def words : List String := ["ואלא", "אותו", "למה", "לי", "לכדתניא", "(ויקרא", "כב,", "כג)", "נדבה", "תעשה", "אותו", "אותו", "תעשה", "נדבה", "ואי", "אתה", "עושה", "תמים", "נדבה", "לבדק", "הבית", "מיכן", "אמרו", "המקדיש", "תמימים", "לבדק", "הבית", "עובר", "בעשה"]

abbrev breach304 (unblemished maintenance : Bool) := unblemished && maintenance

theorem textualCase (u : Bool) :
    ((words.drop 8).take 3 = ["נדבה", "תעשה", "אותו"] ∧
     (words.drop 14).take 7 = ["ואי", "אתה", "עושה", "תמים", "נדבה", "לבדק", "הבית"]) ∧
    (breach304 u true = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u m : Bool) :
    ((words.drop 23).take 6 = ["המקדיש", "תמימים", "לבדק", "הבית", "עובר", "בעשה"]) ∧
    (breach304 u m = false ↔ u = false ∨ m = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases m <;> decide

end Talmud.TheRestrictiveItInTempleMaintenance
