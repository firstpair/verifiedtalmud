import VerifiedTalmud.Catalog

namespace Talmud.RivalInheritance
open Catalog
set_option autoImplicit false

def objections (f s l : Prop) := ((s ↔ f) ∧ (l ↔ ¬f))

theorem exclusive (f s l : Prop) (h : objections f s l) : (s ∨ l) ∧ ¬(s ∧ l) := by
  unfold objections at *
  grind

theorem reversal (f s l u v : Prop) (h : objections f s l) (k : objections (¬f) u v) : (s ↔ v) ∧ (l ↔ u) ∧ ¬(s ↔ u) := by
  unfold objections at *
  grind

end Talmud.RivalInheritance
