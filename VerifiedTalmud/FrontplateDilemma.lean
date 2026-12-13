import VerifiedTalmud.Catalog

namespace Talmud.FrontplateDilemma
open Catalog
set_option autoImplicit false

def objections (p : Person) (f h e : Prop) := p=«rabbi-yose-b-chalafta» ∧ (¬f ∧ ¬h ∧ ¬e)

theorem noRoute (f h e : Prop) (x : objections «rabbi-yose-b-chalafta» f h e) : ¬(f ∨ h ∧ e) := by
  unfold objections at *
  grind

theorem independent (f h e : Prop) (x : objections «rabbi-yose-b-chalafta» f h e) (a b : Prop) : ¬(h ∧ b) ∧ ¬(a ∧ e) ∧ ((a ∧ b) → ¬objections «rabbi-yose-b-chalafta» f a b) := by
  unfold objections at *
  grind

end Talmud.FrontplateDilemma
