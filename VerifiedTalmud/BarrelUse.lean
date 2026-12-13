import VerifiedTalmud.Catalog

namespace Talmud.BarrelUse
open Catalog
set_option autoImplicit false

def usable (p : Person) (i c : Prop) := p=«rav-ashi» ∧ (i ∨ c)

theorem separate (i : Prop) : usable «rav-ashi» i True ∧ ¬usable «rav-ashi» i False ↔ ¬i := by
  unfold usable at *
  grind

theorem infer (i c : Prop) (h : usable «rav-ashi» i c) (a : ¬c) : i ∧ usable «rav-ashi» True True ∧ ¬usable «rav-ashi» False False := by
  unfold usable at *
  grind

end Talmud.BarrelUse
