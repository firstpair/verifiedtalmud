import VerifiedTalmud.Catalog

namespace Talmud.GermanReport
open Catalog
set_option autoImplicit false

def explanation (p : Person) (g s : Prop) := p=«rav» ∧ (s ↔ g) ∨ p=«shmuel-(amora)» ∧ (s ↔ ¬g)

theorem contrast (g a b : Prop) (x : explanation «rav» g a) (y : explanation «shmuel-(amora)» g b) : (a ↔ ¬b) ∧ ¬(a ∧ b) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold explanation at *
  grind

theorem exchange (g a b : Prop) (x : explanation «rav» g a) (y : explanation «shmuel-(amora)» g b) : explanation «rav» (¬g) b ∧ explanation «shmuel-(amora)» (¬g) a := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold explanation at *
  grind

end Talmud.GermanReport
