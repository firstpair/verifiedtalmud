import VerifiedTalmud.Catalog

namespace Talmud.BrokenImageScope
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 3:11:5.
MODELING: Test the proposed Jewish ownership restriction on Johanan’s prohibition against the premise allowing an image not to be restored. Leave restored pieces outside this allowance. -/

def restriction (p : Person) (jewish : Prop) (barred : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (jewish → barred)

def allowance (jewish : Prop) (restored : Prop) (barred : Prop) := ¬jewish ∧ ¬restored → ¬barred

theorem ownershipDiagnostic (jewish : Prop) (restored : Prop) (barred : Prop) : ¬restored → (restriction «rabbi-yochanan-b-napacha» jewish barred ∧ allowance jewish restored barred ↔ (barred ↔ jewish)) := by
  unfold restriction allowance at *
  grind

theorem scopeNeeded (jewish : Prop) (restored : Prop) (barred : Prop) : ¬restored → ¬jewish → allowance jewish restored barred → ¬barred ∧ restriction «rabbi-yochanan-b-napacha» jewish barred := by
  unfold restriction allowance at *
  grind

end Talmud.BrokenImageScope
