import VerifiedTalmud.Catalog

namespace Talmud.RoyalPrestige
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 2:3:4.
MODELING: Compare Judah’s commendation of a willing king with the objection about royal honor. Add a normative bar on commendation of harm only conditionally. -/

def direction (p : Person) (willing : Prop) (commended : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (willing → commended)

def objection (commended : Prop) (injury : Prop) := commended → injury

def principle (commended : Prop) (injury : Prop) := injury → ¬commended

theorem tension (willing : Prop) (commended : Prop) (injury : Prop) : direction «rabbi-yehudah-b-ilai» willing commended → willing → ¬(objection commended injury ∧ principle commended injury) := by
  unfold direction objection principle at *
  grind

theorem conditionalLimit (willing : Prop) (commended : Prop) (injury : Prop) : ¬willing → (direction «rabbi-yehudah-b-ilai» willing commended ∧ objection commended injury ∧ principle commended injury ↔ ¬commended) := by
  unfold direction objection principle at *
  grind

end Talmud.RoyalPrestige
