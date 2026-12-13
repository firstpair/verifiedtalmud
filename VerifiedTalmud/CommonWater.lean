import VerifiedTalmud.Catalog

namespace Talmud.CommonWater
open Catalog
set_option autoImplicit false

def support (p : Person) (r w g : Prop) := p=«rav-ashi» ∧ (r ↔ ¬w) ∧ (r ↔ ¬g)

theorem counter (r w g : Prop) (h : support «rav-ashi» r w g) : (w ↔ g) ∧ (w → ¬r) := by
  unfold support at *
  grind

theorem grain (r w : Prop) (h : support «rav-ashi» r w w) : ¬support «rav-ashi» r w False ↔ ¬r ∧ w := by
  unfold support at *
  grind

end Talmud.CommonWater
