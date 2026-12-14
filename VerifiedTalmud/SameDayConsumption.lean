import VerifiedTalmud.Catalog

namespace Talmud.SameDayConsumption
open Catalog

/- SOURCE: Chullin 14a:1–2.
MODELING: Compare Mishnah validity with Rav's same-day prohibition. Treat later permission as unsettled. -/

def report (p : Person) (valid : Prop) (sameDay : Prop) (allowed : Prop) := p=rav ∧ valid ∧ (sameDay → ¬allowed)

def blanket (valid : Prop) (allowed : Prop) := valid → allowed

theorem distinctConcepts (valid : Prop) (sameDay : Prop) (allowed : Prop) : report rav valid sameDay allowed → sameDay → ¬blanket valid allowed := by
  unfold report blanket at *
  grind

theorem noLaterInference (valid : Prop) (sameDay : Prop) : valid → ¬sameDay → ∀ b : Prop, report rav valid sameDay b := by
  unfold report at *
  grind

end Talmud.SameDayConsumption
