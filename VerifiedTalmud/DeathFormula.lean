import VerifiedTalmud.Catalog

namespace Talmud.DeathFormula
open Catalog
set_option autoImplicit false

def present (p : Person) (t a : Prop) := p=«abaye» ∧ (a ↔ t)

theorem contrast (t a : Prop) (h : present «abaye» t a) : present «abaye» (¬t) (¬a) ∧ ¬present «abaye» (¬t) a := by
  unfold present at *
  grind

theorem recover (t a b : Prop) (h : present «abaye» t a) (g : present «abaye» t b) : (a ↔ b) ∧ (¬a → ¬t) := by
  unfold present at *
  grind

end Talmud.DeathFormula
