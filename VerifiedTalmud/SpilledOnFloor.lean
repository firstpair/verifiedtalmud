import VerifiedTalmud.Catalog
/-! 93a:17. Yes. Floor. -/
namespace Talmud.SpilledOnFloor
open Catalog

def words : List String := ["נשפך", "על", "הרצפה", "כו':"]

abbrev spilled5188 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["נשפך"]) ∧
    (spilled5188 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["על", "הרצפה", "כו':"]) ∧
    (spilled5188 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpilledOnFloor
