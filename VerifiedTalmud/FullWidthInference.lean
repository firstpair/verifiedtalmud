import VerifiedTalmud.Catalog

namespace Talmud.FullWidthInference
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 3:3:3.
MODELING: Model the first a fortiori comparison as conditional on the relevant ordering of stringency. Do not transfer to a different planting context without that ordering. -/

def baseRule (p : Person) (full : Prop) := p=Person.akiva ∧ full

def projection (p : Person) (full : Prop) (stricter : Prop) (required : Prop) := p=«rabbi-yishmael-b-elisha» ∧ (full ∧ stricter → required)

theorem consequenceOfOrdering (full : Prop) (stricter : Prop) (required : Prop) : baseRule Person.akiva full → projection «rabbi-yishmael-b-elisha» full stricter required → stricter → required := by
  unfold baseRule projection at *
  grind

theorem limitAcrossCases (full : Prop) (stricter : Prop) (required : Prop) : baseRule Person.akiva full → ¬required → (projection «rabbi-yishmael-b-elisha» full stricter required ↔ ¬stricter) := by
  unfold baseRule projection at *
  grind

end Talmud.FullWidthInference
