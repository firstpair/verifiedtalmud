import VerifiedTalmud.Catalog
/-! 12a:1. The flag says whether it is juxtaposed. The lamps. -/
namespace Talmud.JuxtaposedWithTheLamps
open Catalog

def words : List String := ["דאיתקש", "לנרות"]

abbrev afternoon2977 (juxtaposed : Bool) : Bool := juxtaposed

theorem textualCase  :
    ((words.drop 0).take 1 = ["דאיתקש"]) ∧
    (afternoon2977 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["לנרות"]) ∧
    (afternoon2977 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JuxtaposedWithTheLamps
