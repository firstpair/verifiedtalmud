import VerifiedTalmud.Catalog

namespace Talmud.UnsecuredFind
open Catalog
set_option autoImplicit false

def field (p : Person) (s a : Prop) := p=«shmuel-(amora)» ∧ (s ∨ a)

theorem separate (s a : Prop) : field «shmuel-(amora)» s a ∧ ¬a ↔ s ∧ ¬a := by
  unfold field at *
  grind

theorem trade (s a : Prop) : (field «shmuel-(amora)» s a ↔ field «shmuel-(amora)» (¬s) (¬a)) ↔ ¬(s ↔ a) := by
  unfold field at *
  grind

end Talmud.UnsecuredFind
