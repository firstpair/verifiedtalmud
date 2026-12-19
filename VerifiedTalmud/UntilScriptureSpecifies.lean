import VerifiedTalmud.Catalog
/-! 27b:1. Specified. Scripture. -/
namespace Talmud.UntilScriptureSpecifies
open Catalog

def words : List String := ["עד", "שיפרוט", "לך", "הכתוב", "יחדיו"]

abbrev specify4469 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["עד", "שיפרוט", "לך"]) ∧
    (specify4469 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["הכתוב", "יחדיו"]) ∧
    (specify4469 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilScriptureSpecifies
