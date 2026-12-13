import VerifiedTalmud.Catalog

namespace Talmud.OffspringScopeVersions
open Catalog

/- SOURCE: Temurah 30b:3–4.
MODELING: Compare the reports about offspring, with participation marking the first shared-action rationale and bulk denoting the supplementary reason offered in the stricter version for dedication or worship of the mother. No broad hereditary rule. -/

def shared (p : Person) (participated : Prop) := p=rava ∧ participated

def expanded (p : Person) (participated : Prop) (motherOnly : Prop) (bulk : Prop) := p=rava ∧ (participated ∨ motherOnly ∧ bulk)

theorem differenceInReasons (participated : Prop) (motherOnly : Prop) (bulk : Prop) : expanded rava participated motherOnly bulk ∧ ¬shared rava participated ↔ ¬participated ∧ motherOnly ∧ bulk := by
  unfold shared expanded at *
  grind

theorem limitsOfDistinction (participated : Prop) (motherOnly : Prop) : shared rava participated → expanded rava participated motherOnly True ∧ expanded rava participated motherOnly False := by
  unfold shared expanded at *
  grind

end Talmud.OffspringScopeVersions
