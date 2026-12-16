import VerifiedTalmud.Catalog
/-! 19b:1. Rabbi Yehuda’s example on 19a concerns unspecified teruma. Familiarity with the chamber collection is the varying premise. In this comparison doubt persists where both meanings are familiar, yet the inferred rule forbids. Explicit designations are outside the test. -/
namespace Talmud.FamiliarityWithTheChamberCollection
open Catalog

def words : List String := ["הא", "מכירין", "אסורין"]

abbrev disputed746 (familiar unspecified : Bool) := familiar && unspecified

theorem textualCase (f : Bool) :
    ((words.drop 0).take 3 = ["הא", "מכירין", "אסורין"]) ∧
    (disputed746 f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 0).take 3 = ["הא", "מכירין", "אסורין"]) ∧
    (¬ (∀ f : Bool, disputed746 f true = false)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact (by decide : disputed746 true true ≠ false) (h true)

end Talmud.FamiliarityWithTheChamberCollection
