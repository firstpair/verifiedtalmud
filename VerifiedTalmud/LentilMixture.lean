import VerifiedTalmud.Catalog

namespace Talmud.LentilMixture
open Catalog

/- SOURCE: Eruvin 81a:13–14.
MODELING: Treat pure lentil bread as Rav’s admitted case. Contrast the mixed loaf raised as an objection. No rule is asserted for all mixtures. -/

def reading (p : Person) (lentil : Prop) (other : Prop) (usable : Prop) := p=rav ∧ (lentil ∧ ¬other → usable)

def challenge (lentil : Prop) (usable : Prop) := lentil ∧ ¬usable

theorem requiredDistinction (lentil : Prop) (other : Prop) (usable : Prop) : challenge lentil usable → (reading rav lentil other usable ↔ other) := by
  unfold reading challenge at *
  grind

theorem overgeneralization (lentil : Prop) (other : Prop) (usable : Prop) : challenge lentil usable → other → ¬(lentil → usable) ∧ reading rav lentil other usable := by
  unfold reading challenge at *
  grind

end Talmud.LentilMixture
