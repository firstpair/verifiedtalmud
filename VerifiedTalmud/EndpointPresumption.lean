import VerifiedTalmud.Catalog

namespace Talmud.EndpointPresumption
open Catalog

/- SOURCE: Niddah 68a:14–15.
MODELING: Use the standalone ritual status case. Contrast Rav's conclusion from two positive observations with Levi's possibility of interruption. Gap denotes admissibility of that possibility. -/

def conclude (p : Person) (initial : Prop) (current : Prop) (definite : Prop) := p=rav ∧ (initial ∧ current → definite)

def doubt (gap : Prop) (definite : Prop) := gap → ¬definite

theorem conflictCondition (initial : Prop) (current : Prop) (gap : Prop) (definite : Prop) : conclude rav initial current definite → doubt gap definite → initial → current → ¬gap := by
  unfold conclude doubt at *
  grind

theorem informationLoss (initial : Prop) (current : Prop) (gap : Prop) (definite : Prop) : gap → doubt gap definite → (conclude rav initial current definite ↔ ¬initial ∨ ¬current) := by
  unfold conclude doubt at *
  grind

end Talmud.EndpointPresumption
