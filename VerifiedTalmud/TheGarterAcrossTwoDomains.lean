import VerifiedTalmud.Catalog
/-! 63a:6. Record purity and permission to go out as separate components. Counterassignments test logical sufficiency only. Neither asserts an alternative legal ruling. -/
namespace Talmud.TheGarterAcrossTwoDomains
open Catalog

def words : List String := ["בירית", "טהורה", "ויוצאין", "בה", "בשבת"]

abbrev garter65 (pure permitted : Bool) := pure && permitted

theorem textualCase (p s : Bool) :
    ((words.drop 0).take 5 = ["בירית", "טהורה", "ויוצאין", "בה", "בשבת"]) ∧
    (garter65 p s = true ↔ p = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence  :
    ((words.drop 0).take 2 = ["בירית", "טהורה"] ∧
     (words.drop 2).take 3 = ["ויוצאין", "בה", "בשבת"]) ∧
    (garter65 true true = true ∧ garter65 true false = false ∧ garter65 false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheGarterAcrossTwoDomains
