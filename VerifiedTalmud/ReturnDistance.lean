import VerifiedTalmud.Catalog

namespace Talmud.ReturnDistance
open Catalog

/- SOURCE: Pesachim 46a:10–12.
MODELING: Use a positive tick scale per mil. Compare the four-mil forward measure with the inferred strictly sub-mil return requirement, fixing the forward endpoint as included. -/

def front (p : Person) (distance : Nat) (mil : Nat) := p=«rabbi-shimon-b-lakish» ∧ distance≤4*mil

def back (distance : Nat) (mil : Nat) := distance<mil

theorem onewayInterval (distance : Nat) (mil : Nat) : 0<mil → (¬(front «rabbi-shimon-b-lakish» distance mil ↔ back distance mil) ↔ mil≤distance ∧ distance≤4*mil) := by
  unfold front back at *
  grind

theorem firstLostReturn (distance : Nat) (mil : Nat) : 0<mil → back distance mil → ¬back (distance+1) mil → distance+1=mil ∧ front «rabbi-shimon-b-lakish» (distance+1) mil := by
  unfold front back at *
  grind

end Talmud.ReturnDistance
