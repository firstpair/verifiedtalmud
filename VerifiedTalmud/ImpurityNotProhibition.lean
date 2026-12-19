import VerifiedTalmud.Catalog
/-! 18a:12. We say. Not. -/
namespace Talmud.ImpurityNotProhibition
open Catalog

def words : List String := ["טומאה", "קאמרינן", "איסור", "לא", "קאמרינן"]

abbrev prohibition4737 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["טומאה", "קאמרינן"]) ∧
    (prohibition4737 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["איסור", "לא", "קאמרינן"]) ∧
    (prohibition4737 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpurityNotProhibition
