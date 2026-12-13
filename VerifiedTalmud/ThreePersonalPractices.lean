import VerifiedTalmud.Catalog

namespace Talmud.ThreePersonalPractices
open Catalog

/- SOURCE: Sotah 39a:4.
MODELING: Apply Elazar ben Shammua's three recollections to one occasion. Treat a prior blessing as necessary only when hands were raised. No causal claim about lifespan is made. -/

def conduct (p : Person) (shortcut : Prop) (stepped : Prop) (raised : Prop) (blessed : Prop) := p=«rabbi-elazar-b-shamua» ∧ ¬shortcut ∧ ¬stepped ∧ (raised → blessed)

theorem noBlessingRecorded (shortcut : Prop) (stepped : Prop) (raised : Prop) (blessed : Prop) : ¬blessed → (conduct «rabbi-elazar-b-shamua» shortcut stepped raised blessed ↔ ¬shortcut ∧ ¬stepped ∧ ¬raised) := by
  unfold conduct at *
  grind

theorem whenBlessingMatters (shortcut : Prop) (stepped : Prop) (raised : Prop) : ¬(conduct «rabbi-elazar-b-shamua» shortcut stepped raised False ↔ conduct «rabbi-elazar-b-shamua» shortcut stepped raised True) ↔ raised ∧ ¬shortcut ∧ ¬stepped := by
  unfold conduct at *
  grind

end Talmud.ThreePersonalPractices
