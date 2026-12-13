import VerifiedTalmud.Catalog

namespace Talmud.FarAndNear
open Catalog
set_option autoImplicit false

def change (p : Person) (s d : Prop) := p=«shmuel-(amora)» ∧ (s ∧ ¬d)

theorem joint (s a b : Prop) : change «shmuel-(amora)» s (a ∨ b) ↔ change «shmuel-(amora)» s a ∧ change «shmuel-(amora)» s b := by
  unfold change at *
  grind

theorem objection (s d : Prop) (x : change «shmuel-(amora)» s d) (h : s → d) : False := by
  unfold change at *
  grind

end Talmud.FarAndNear
