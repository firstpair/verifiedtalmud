import VerifiedTalmud.Catalog

namespace Talmud.AlleyReconciliation
open Catalog

/- SOURCE: Berakhot 24b:13–15.
MODELING: Huna's two reports concern walking with the mouth covered and standing. Treat movement and standing as exhaustive. The uncovered walking case is left open. -/

def walking (p : Person) (moving : Prop) (covered : Prop) (permitted : Prop) := p=«rav-huna» ∧ (moving ∧ covered → permitted)

def standing (moving : Prop) (permitted : Prop) := ¬moving → ¬permitted

theorem determinedDomain (moving : Prop) (covered : Prop) (permitted : Prop) : covered → (walking «rav-huna» moving covered permitted ∧ standing moving permitted ↔ (permitted ↔ moving)) := by
  unfold walking standing at *
  grind

theorem undecidedDomain (moving : Prop) (covered : Prop) : walking «rav-huna» moving covered True ∧ standing moving True ∧ walking «rav-huna» moving covered False ∧ standing moving False ↔ moving ∧ ¬covered := by
  unfold walking standing at *
  grind

end Talmud.AlleyReconciliation
