import VerifiedTalmud.Catalog
/-! 20b:1. The flag says whether sold to idolatry. Idol worship itself. -/
namespace Talmud.SoldToIdolatryItself
open Catalog

def words : List String := ["זה", "הנמכר", "לעבודת", "כוכבים", "עצמה"]

abbrev stringent3430 (idolatry : Bool) : Bool := idolatry

theorem textualCase  :
    ((words.drop 0).take 2 = ["זה", "הנמכר"]) ∧
    (stringent3430 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["לעבודת", "כוכבים", "עצמה"]) ∧
    (stringent3430 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SoldToIdolatryItself
