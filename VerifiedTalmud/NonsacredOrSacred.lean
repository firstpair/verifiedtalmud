import VerifiedTalmud.Catalog
/-! 29a:13. Asked. Asked. -/
namespace Talmud.NonsacredOrSacred
open Catalog

def words : List String := ["הי", "בחולין", "והי", "בקדשים"]

abbrev asked4047 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["הי", "בחולין"]) ∧
    (asked4047 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["והי", "בקדשים"]) ∧
    (asked4047 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NonsacredOrSacred
