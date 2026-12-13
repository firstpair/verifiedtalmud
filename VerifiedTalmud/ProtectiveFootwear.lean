import VerifiedTalmud.Catalog

namespace Talmud.ProtectiveFootwear
open Catalog
set_option autoImplicit false

def comparison (p : Person) (g v w : Prop) := p=«rava» ∧ ((v ↔ g) ∧ (w ↔ g))

theorem invariance (g v w : Prop) (h : comparison «rava» g v w) : v ↔ w := by
  unfold comparison at *
  grind

theorem difference (g v w h x y : Prop) (a : comparison «rava» g v w) (b : comparison «rava» h x y) (e : v) (n : ¬y) : g ∧ ¬h ∧ w ∧ ¬x := by
  unfold comparison at *
  grind

end Talmud.ProtectiveFootwear
