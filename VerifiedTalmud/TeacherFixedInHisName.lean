import VerifiedTalmud.Catalog
/-! 32a:1. His teacher. His name. -/
namespace Talmud.TeacherFixedInHisName
open Catalog

def words : List String := ["וקבעיה", "רביה", "בשמיה:"]

abbrev named4674 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["וקבעיה", "רביה"]) ∧
    (named4674 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["בשמיה:"]) ∧
    (named4674 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TeacherFixedInHisName
