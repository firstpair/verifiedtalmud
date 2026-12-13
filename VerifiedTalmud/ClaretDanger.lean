import VerifiedTalmud.Catalog

namespace Talmud.ClaretDanger
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 14:3:2.
MODELING: Treat pleasure and medicinal use as alternatives. Test the internal-treatment objection and its restriction to danger. -/

def objection (pleasure : Prop) (inside : Prop) := pleasure ∨ inside

def qualified (p : Person) (pleasure : Prop) (danger : Prop) (inside : Prop) := p=«rebbi-simeon-b-carsana» ∧ (pleasure ∨ (inside ∧ danger))

theorem excessCases (pleasure : Prop) (danger : Prop) (inside : Prop) : objection pleasure inside ∧ ¬qualified «rebbi-simeon-b-carsana» pleasure danger inside ↔ inside ∧ ¬danger ∧ ¬pleasure := by
  unfold objection qualified at *
  grind

theorem dangerSensitivity (pleasure : Prop) (inside : Prop) : qualified «rebbi-simeon-b-carsana» pleasure True inside ∧ ¬qualified «rebbi-simeon-b-carsana» pleasure False inside ↔ inside ∧ ¬pleasure := by
  unfold qualified at *
  grind

end Talmud.ClaretDanger
