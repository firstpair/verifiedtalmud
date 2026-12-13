import VerifiedTalmud.Catalog

namespace Talmud.FeastFowl
open Catalog
set_option autoImplicit false

def reading (p : Person) (f : Prop) := p=«rav» ∧ f ∨ p=«shmuel-(amora)» ∧ ¬f

theorem distinguish (f : Prop) : (reading «rav» f ∨ reading «shmuel-(amora)» f) ∧ ¬(reading «rav» f ∧ reading «shmuel-(amora)» f) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold reading at *
  grind

theorem unknown (k : Prop → Prop) (x : k True) (y : k False) : ¬(∀ u, k u → reading «rav» u) ∧ ¬(∀ u, k u → reading «shmuel-(amora)» u) := by
  have distinct : «rav» ≠ «shmuel-(amora)» := by decide
  unfold reading at *
  grind

end Talmud.FeastFowl
