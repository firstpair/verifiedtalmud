import VerifiedTalmud.Catalog
/-! 47a:1. Of. Enmity. -/
namespace Talmud.BecauseOfEnmity
open Catalog

def words : List String := ["משום", "איבה:"]

abbrev enmity5673 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["משום"]) ∧
    (enmity5673 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["איבה:"]) ∧
    (enmity5673 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BecauseOfEnmity
