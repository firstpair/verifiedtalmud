import VerifiedTalmud.Catalog

namespace Talmud.FitnessBeforeNight
open Catalog
set_option autoImplicit false

def tests (p : Person) (v n e b : Prop) := p=«abaye» ∧ ((e ↔ v ∧ n) ∧ (b ↔ v))

theorem split (v n e b : Prop) (x : tests «abaye» v n e b) : (¬(e ↔ b) ↔ v ∧ ¬n) ∧ (e → b) := by
  unfold tests at *
  grind

theorem prior (n e : Prop) (x : tests «abaye» False n e False) : ¬e ∧ tests «abaye» False (¬n) e False := by
  unfold tests at *
  grind

end Talmud.FitnessBeforeNight
