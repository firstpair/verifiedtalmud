import VerifiedTalmud.Catalog

namespace Talmud.SharedCourtyardUses
open Catalog

/- SOURCE: Bava Kamma 14a:12–15.
MODELING: Compare the objection and response in a shared courtyard. Assume ox use implies produce use within the cases under comparison. Flags denote joint designation. -/

def objection (p : Person) (fruit : Prop) := p=«rav-zera» ∧ ¬fruit

def response (p : Person) (oxen : Prop) := p=abaye ∧ ¬oxen

theorem exactDispute (fruit : Prop) (oxen : Prop) : (oxen → fruit) → (¬(objection «rav-zera» fruit ↔ response abaye oxen) ↔ fruit ∧ ¬oxen) := by
  unfold objection response at *
  grind

theorem changeOfAuthorization (fruit : Prop) (oxen : Prop) : fruit → oxen → ¬response abaye oxen ∧ response abaye False ∧ ¬objection «rav-zera» fruit := by
  unfold objection response at *
  grind

end Talmud.SharedCourtyardUses
