import VerifiedTalmud.Catalog

namespace Talmud.FragmentReadiness
open Catalog
set_option autoImplicit false

def move (p : Person) (u b n : Prop) := p=«shmuel-(amora)» ∧ (u ∧ (b ∨ ¬n))

theorem difference (u b : Prop) : (move «shmuel-(amora)» u b False ∧ ¬ move «shmuel-(amora)» u b True) ↔ u ∧ ¬b := by
  unfold move at *
  grind

theorem unanimous (u b : Prop) : (∀ n, move «shmuel-(amora)» u b n) ↔ u ∧ b := by
  unfold move at *
  constructor
  · intro h
    have a := h True
    grind
  · grind

end Talmud.FragmentReadiness
