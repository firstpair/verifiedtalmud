import VerifiedTalmud.Catalog

namespace Talmud.PriestInclusions
open Catalog
set_option autoImplicit false

def basis (p : Person) (w b : Prop) := (p=«rabbi-yishmael-b-elisha» ∧ w) ∨ (p=«rabbi-akiva» ∧ b)

theorem separate (w b : Prop) : (basis «rabbi-akiva» w b ∧ ¬ basis «rabbi-yishmael-b-elisha» w b) ↔ b ∧ ¬w := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold basis at *
  grind

theorem exclusive (w b : Prop) (x : ¬(w ∧ b)) : ¬ (basis «rabbi-akiva» w b ∧ basis «rabbi-yishmael-b-elisha» w b) := by
  have distinct : «rabbi-yishmael-b-elisha» ≠ «rabbi-akiva» := by decide
  unfold basis at *
  grind

end Talmud.PriestInclusions
