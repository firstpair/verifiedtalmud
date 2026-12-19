import VerifiedTalmud.Catalog
/-! 8a:1. In. Loose. -/
namespace Talmud.LooseEarth
open Catalog

def words : List String := ["בעפר", "תיחוח"]

abbrev loose5660 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["בעפר"]) ∧
    (loose5660 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["תיחוח"]) ∧
    (loose5660 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LooseEarth
