import VerifiedTalmud.Catalog
/-! 50b:13-16. Rabbi Shimon’s comparison concerns the direction of the two exceptions. -/
namespace Talmud.TwoDeparturesFromGeneralRules
open Catalog

inductive Change where | stricter | lighter deriving DecidableEq
def parallelChanges (p : Person) (married betrothed : Change) :=
  p = «shimon-bar-yochai» ∧ married = betrothed

theorem conclusion (c : Change) (h : parallelChanges «shimon-bar-yochai» .stricter c) :
    c = .stricter := by exact h.2.symm

theorem direction  :
    parallelChanges «shimon-bar-yochai» .lighter .lighter ∧ ¬ parallelChanges «shimon-bar-yochai» .stricter .lighter := by exact ⟨⟨rfl,rfl⟩, fun h => by cases h.2⟩

end Talmud.TwoDeparturesFromGeneralRules
