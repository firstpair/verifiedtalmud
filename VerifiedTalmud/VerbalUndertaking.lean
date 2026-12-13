import VerifiedTalmud.Catalog

namespace Talmud.VerbalUndertaking
open Catalog
set_option autoImplicit false

def obligation (p : Person) (l v : Prop) := p=«shmuel-(amora)» ∧ (v → l)

theorem alternative (l v : Prop) (x : obligation «shmuel-(amora)» l v) (a : v) : l ∧ ¬ obligation «shmuel-(amora)» (¬l) v := by
  unfold obligation at *
  grind

theorem asymmetry (l v : Prop) (x : obligation «shmuel-(amora)» l v) : (¬l → ¬v) ∧ (obligation «shmuel-(amora)» l False) ∧ (¬ obligation «shmuel-(amora)» False v ↔ v) := by
  unfold obligation at *
  grind

end Talmud.VerbalUndertaking
