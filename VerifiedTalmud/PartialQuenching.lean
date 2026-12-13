import VerifiedTalmud.Catalog

namespace Talmud.PartialQuenching
open Catalog
set_option autoImplicit false

def defense (p : Person) (c m w : Prop) := p=«shmuel-(amora)» ∧ (¬c ∨ (m ∧ ¬w))

theorem necessity (m w : Prop) : defense «shmuel-(amora)» True m w ↔ m ∧ ¬w := by
  unfold defense at *
  grind

theorem waiting (c m : Prop) : (defense «shmuel-(amora)» c m False ∧ ¬defense «shmuel-(amora)» c m True) ↔ c ∧ m := by
  unfold defense at *
  grind

end Talmud.PartialQuenching
