import VerifiedTalmud.Catalog

namespace Talmud.InferenceSilence
open Catalog
set_option autoImplicit false

def openQuestion (p : Person) (v b : Prop) := p=«rabbi-elazar-b-pedat» ∧ (¬v ∧ ¬b)

theorem scope (v b : Prop) (x : openQuestion «rabbi-elazar-b-pedat» v b) : ¬(v ∨ b) ∧ ¬(v ↔ ¬b) := by
  unfold openQuestion at *
  grind

theorem extra (v b : Prop) : (¬b ∧ ¬ openQuestion «rabbi-elazar-b-pedat» v b) ↔ v ∧ ¬b := by
  unfold openQuestion at *
  grind

end Talmud.InferenceSilence
