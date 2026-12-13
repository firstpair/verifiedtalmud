import VerifiedTalmud.Catalog

namespace Talmud.EvidenceDependence
open Catalog

/- SOURCE: Bava Kamma 70b:2–6.
MODELING: Model Abaye’s response to the half-matter objection. In a two-stage report, allow dependence of the second on the first whenever the first has independent standing. Test this route alone. -/

def sufficient (p : Person) (first second dependent : Prop) :=
 p=abaye ∧ first ∧ (second ∨ dependent)

theorem order (a b : Prop) : sufficient abaye a b True ∧ ¬sufficient abaye b a True ↔ a ∧ ¬b := by
  unfold sufficient at *
  grind

theorem both (a b d : Prop) : sufficient abaye a b d ∧ sufficient abaye b a d ↔ a ∧ b := by
  unfold sufficient at *
  grind

end Talmud.EvidenceDependence
