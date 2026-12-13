import VerifiedTalmud.Catalog

namespace Talmud.SkinAgreement
open Catalog
set_option autoImplicit false

def reading (p : Person) (i s : Prop) := p=«rav-ashi» ∧ (¬i ∧ s)

theorem scope (i s : Prop) (x : reading «rav-ashi» i s) : ¬(s → i) ∧ ¬(¬i → ¬s) := by
  unfold reading at *
  grind

theorem label (i s : Prop) (u : Prop) (x : reading «rav-ashi» i s) (h : u ↔ ¬s) : ¬u ∧ ¬(u ↔ ¬i) := by
  unfold reading at *
  grind

end Talmud.SkinAgreement
