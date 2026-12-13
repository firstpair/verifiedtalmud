import VerifiedTalmud.Catalog

namespace Talmud.WineSymmetry
open Catalog
set_option autoImplicit false

def heave (p : Person) (w v a : Prop) := p=«rabbi-yishmael-b-yose» ∧ ((a ↔ w) ∧ (¬a → v) ∧ (a → v))

theorem asymmetry (w v a : Prop) (h : heave «rabbi-yishmael-b-yose» w v a) : v ∧ (heave «rabbi-yishmael-b-yose» (¬w) v (¬a)) := by
  unfold heave at *
  grind

theorem inference (v a : Prop) : (heave «rabbi-yishmael-b-yose» True v a ∨ heave «rabbi-yishmael-b-yose» False v a) ↔ v := by
  unfold heave at *
  grind

end Talmud.WineSymmetry
