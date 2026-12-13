import VerifiedTalmud.Catalog

namespace Talmud.WallContact
open Catalog

/- SOURCE: Chullin 48a:2.
MODELING: Naḥman distinguishes a simple adhesion from one with growths. Contrast the competing view treating either as cause for concern. Only the threshold for inquiry is modeled. -/

def wallContact (p : Person) (adhesion : Prop) (growth : Prop) := p=«rav-nachman-b-yaakov» ∧ (adhesion ∧ growth)

theorem criterion (adhesion : Prop) (growth : Prop) : adhesion ∧ ¬wallContact «rav-nachman-b-yaakov» adhesion growth ↔ adhesion ∧ ¬growth := by
  unfold wallContact at *
  grind

theorem consequence (adhesion : Prop) : wallContact «rav-nachman-b-yaakov» adhesion True ∧ ¬wallContact «rav-nachman-b-yaakov» adhesion False ↔ adhesion := by
  unfold wallContact at *
  grind

end Talmud.WallContact
