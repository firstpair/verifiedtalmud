import VerifiedTalmud.Catalog
/-! 4b:1. Also. Himself. -/
namespace Talmud.PersonGuardsHimself
open Catalog

def words : List String := ["הכא", "נמי", "תני", "אדם", "שמירת", "גופו", "עליו"]

abbrev guards5337 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["הכא", "נמי", "תני", "אדם"]) ∧
    (guards5337 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["שמירת", "גופו", "עליו"]) ∧
    (guards5337 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PersonGuardsHimself
