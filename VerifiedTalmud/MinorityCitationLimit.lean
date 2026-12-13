import VerifiedTalmud.Catalog

namespace Talmud.MinorityCitationLimit
open Catalog

/- SOURCE: Yevamot 83a:1–3.
MODELING: Encode the qualification of Shmuel's deference to an individual in the face of a Mishnah. Displacement is a bar in this argument, not a general rule for every authority. -/

def blanket (singleton : Prop) (considered : Prop) := singleton → considered

def qualified (p : Person) (singleton : Prop) (displaces : Prop) (considered : Prop) := p=«shmuel-(amora)» ∧ (singleton → (considered ↔ ¬displaces))

theorem qualifiedConflict (singleton : Prop) (displaces : Prop) (considered : Prop) : qualified «shmuel-(amora)» singleton displaces considered → (¬blanket singleton considered ↔ singleton ∧ displaces) := by
  unfold blanket qualified at *
  grind

theorem evidenceOfDisplacement (singleton : Prop) (displaces : Prop) (considered : Prop) : singleton → ¬considered → (qualified «shmuel-(amora)» singleton displaces considered ↔ displaces) := by
  unfold qualified at *
  grind

end Talmud.MinorityCitationLimit
