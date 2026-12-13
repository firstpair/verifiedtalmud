import VerifiedTalmud.Catalog

namespace Talmud.SlidingSurface
open Catalog
set_option autoImplicit false

def surface (s c : Prop) := ((s → ¬c) ∧ (¬s → c))

theorem contrast (s c a b : Prop) (h : surface s c) (k : surface a b) : ((c ↔ b) ↔ (s ↔ a)) := by
  unfold surface at *
  grind

theorem exception (s c : Prop) (h : surface s c) : (c → ¬s) ∧ surface (¬s) (¬c) := by
  unfold surface at *
  grind

end Talmud.SlidingSurface
