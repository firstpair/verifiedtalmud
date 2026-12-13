import VerifiedTalmud.Catalog

namespace Talmud.JourneyContingency
open Catalog
set_option autoImplicit false

def trigger (p : Person) (o : Prop) (d : Nat) := p=«abaye» ∧ (o ∨ 30≤d)

theorem early (o : Prop) (d : Nat) (t : d<30) : (trigger «abaye» o d ↔ o) ∧ ¬ trigger «abaye» False d := by
  unfold trigger at *
  grind

theorem remaining (d : Nat) (x : ¬ trigger «abaye» False d) (k : Nat) : (trigger «abaye» False (d+k) ↔ 30-d≤k) ∧ 0<30-d := by
  unfold trigger at *
  grind

end Talmud.JourneyContingency
