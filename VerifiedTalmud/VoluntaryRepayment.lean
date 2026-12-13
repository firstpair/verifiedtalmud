import VerifiedTalmud.Catalog

namespace Talmud.VoluntaryRepayment
open Catalog
set_option autoImplicit false

def priority (p : Person) (s d b : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((s ∧ b) ∨ (¬s ∧ d ∧ ¬b))

theorem choice (s d : Prop) : (priority «rabbi-elazar-b-pedat» s d True ∨ priority «rabbi-elazar-b-pedat» s d False) ↔ s ∨ d := by
  unfold priority at *
  grind

theorem unique (s d b : Prop) (x : priority «rabbi-elazar-b-pedat» s d b) : ¬priority «rabbi-elazar-b-pedat» s d (¬b) ∧ (d → (b ↔ s)) := by
  unfold priority at *
  grind

end Talmud.VoluntaryRepayment
