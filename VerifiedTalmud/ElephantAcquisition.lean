import VerifiedTalmud.Catalog

namespace Talmud.ElephantAcquisition
open Catalog

/- SOURCE: Kiddushin 25b:5.
MODELING: Abaye answers Yosef by supplying two alternatives to lifting in the elephant example. Compare available routes only. -/

def solution (p : Person) (lifted : Prop) (exchange : Prop) (rented : Prop) := p=abaye ∧ (lifted ∨ exchange ∨ rented)

theorem whatTheExampleTests (lifted : Prop) (exchange : Prop) (rented : Prop) : solution abaye lifted exchange rented ∧ ¬lifted ↔ ¬lifted ∧ (exchange ∨ rented) := by
  unfold solution at *
  grind

theorem necessityOfRental (lifted : Prop) (exchange : Prop) (rented : Prop) : solution abaye lifted exchange rented ∧ ¬solution abaye lifted exchange False ↔ rented ∧ ¬lifted ∧ ¬exchange := by
  unfold solution at *
  grind

end Talmud.ElephantAcquisition
