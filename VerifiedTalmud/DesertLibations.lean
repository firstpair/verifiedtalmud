import VerifiedTalmud.Catalog

namespace Talmud.DesertLibations
open Catalog
set_option autoImplicit false

def reading (p : Person) (s w : Prop) := p=«rabbi-akiva» ∧ s ∧ w ∨ p=«rabbi-yishmael-b-elisha» ∧ ¬s ∧ ¬w

theorem correlation (s w : Prop) : (reading «rabbi-akiva» s w ∨ reading «rabbi-yishmael-b-elisha» s w) ↔ (s ↔ w) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold reading at *
  grind

theorem speaker (p : Person) (s w : Prop) (a : reading p s w) : (s ↔ p=«rabbi-akiva») ∧ (¬w ↔ p=«rabbi-yishmael-b-elisha») := by
  have distinct : «rabbi-akiva» ≠ «rabbi-yishmael-b-elisha» := by decide
  unfold reading at *
  grind

end Talmud.DesertLibations
