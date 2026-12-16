import VerifiedTalmud.Catalog
/-! 31b:16. She asks for a gift to Your servant. Offspring of men is preserved as a unit before the ensuing interpretations. -/
namespace Talmud.HannahsRequestForOffspring
open Catalog

def words : List String := ["נתתה", "לאמתך", "זרע", "אנשים"]

abbrev recipient548 := (words.drop 1).take 1
abbrev request548 := words.drop 2

theorem textualCase  :
    ((words.drop 0).take 2 = ["נתתה", "לאמתך"]) ∧
    (recipient548 = ["לאמתך"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["זרע", "אנשים"]) ∧
    (request548 = ["זרע", "אנשים"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HannahsRequestForOffspring
