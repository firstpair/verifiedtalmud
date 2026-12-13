import VerifiedTalmud.Catalog

namespace Talmud.BowlDryness
open Catalog
set_option autoImplicit false

def dry (p : Person) (b f : Prop) := p=«shmuel-(amora)» ∧ b ∧ f

theorem distinguish (b f : Prop) (h : dry «shmuel-(amora)» b f) : ¬dry «shmuel-(amora)» (¬b) f ∧ ¬dry «shmuel-(amora)» b (¬f) ∧ f := by
  unfold dry at *
  grind

theorem witness (b f g : Prop) : dry «shmuel-(amora)» b (f ∨ g) ↔ dry «shmuel-(amora)» b f ∨ dry «shmuel-(amora)» b g := by
  unfold dry at *
  grind

end Talmud.BowlDryness
