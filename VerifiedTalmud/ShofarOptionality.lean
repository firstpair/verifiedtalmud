import VerifiedTalmud.Catalog

namespace Talmud.ShofarOptionality
open Catalog
set_option autoImplicit false

def possible (p : Person) (w b a : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((w → ¬b) ∧ (b → a) ∧ (w → a))

theorem permission (w b a : Prop) (h : possible «rabbi-yose-b-chalafta» w b a) (x : w ∨ b) : a := by
  unfold possible at *
  grind

theorem limit (w b a : Prop) (h : possible «rabbi-yose-b-chalafta» w b a) (x : w) : a ∧ ¬(a → b) := by
  unfold possible at *
  grind

end Talmud.ShofarOptionality
