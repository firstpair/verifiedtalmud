import VerifiedTalmud.Catalog

namespace Talmud.AshHeat
open Catalog
set_option autoImplicit false

def ready (p : Person) (e h : Prop) := p=«rav» ∧ (e ∨ h)

theorem history (e h : Prop) : (ready «rav» e h ↔ ready «rav» (¬e) h) ↔ h := by
  unfold ready at *
  grind

theorem cool (e h : Prop) (a : ready «rav» e h) : ¬ready «rav» e False ↔ ¬e ∧ h := by
  unfold ready at *
  grind

end Talmud.AshHeat
