import VerifiedTalmud.Catalog

namespace Talmud.FragmentColors
open Catalog
set_option autoImplicit false

def appearance (p : Person) (f j b : Prop) := p=«shmuel-(amora)» ∧ ((j ↔ f) ∧ b)

theorem conflict (f j b : Prop) (x : appearance «shmuel-(amora)» f j b) : ((j ↔ b) ↔ f) ∧ (¬f → ¬j ∧ b) := by
  unfold appearance at *
  grind

theorem distinguish (j b : Prop) (x : appearance «shmuel-(amora)» True j b) : appearance «shmuel-(amora)» False (¬j) b ∧ ¬appearance «shmuel-(amora)» False j b := by
  unfold appearance at *
  grind

end Talmud.FragmentColors
