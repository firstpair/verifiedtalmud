import VerifiedTalmud.Catalog
/-! 113b:1. The flag says whether the place is Jerusalem. Only Jerusalem; elsewhere inspection is needed. -/
namespace Talmud.RemovedFromJerusalemOnly
open Catalog

def words : List String := ["הא", "איפני", "נהי", "דאיפני", "מירושלים", "מכולה", "א\"י", "לא", "איפני"]

abbrev inspected2941 (jerusalem : Bool) : Bool := !jerusalem

theorem textualCase  :
    ((words.drop 0).take 2 = ["הא", "איפני"]) ∧
    (inspected2941 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 7 = ["נהי", "דאיפני", "מירושלים", "מכולה", "א\"י", "לא", "איפני"]) ∧
    (inspected2941 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RemovedFromJerusalemOnly
