import VerifiedTalmud.Catalog
/-! 50a:1. The objection to Rava begins on 49b. Lifting the cover lets the insulating fleece fall without handling it. The pair records movement and direct handling of the fleece. In the two routes considered, movement without handling singles out lifting the cover. This reconstructs the objection before the subsequent reply. -/
namespace Talmud.FleeceFallsWithoutHandling
open Catalog

def words : List String := ["נוטל", "את", "הכיסוי", "והן", "נופלות"]

abbrev motion844 (lift handle : Bool) := (lift || handle, handle)

theorem textualCase  :
    ((words.drop 0).take 5 = ["נוטל", "את", "הכיסוי", "והן", "נופלות"]) ∧
    (motion844 true false = (true, false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (lift handle : Bool) :
    ((words.drop 3).take 2 = ["והן", "נופלות"]) ∧
    (motion844 lift handle = (true, false) ↔ lift = true ∧ handle = false) := by
  refine ⟨by decide, ?_⟩
  cases lift <;> cases handle <;> decide

end Talmud.FleeceFallsWithoutHandling
