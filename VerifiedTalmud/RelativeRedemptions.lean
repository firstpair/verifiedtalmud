import VerifiedTalmud.Catalog

namespace Talmud.RelativeRedemptions
open Catalog
set_option autoImplicit false

def redeem (p : Person) (w h : Prop) := p=«rav-sheshet» ∧ (¬w ∧ (w ∨ h))

theorem houses (w h : Prop) (x : redeem «rav-sheshet» w h) : h ∧ ¬(h → w) := by
  unfold redeem at *
  grind

theorem objection (w h : Prop) (x : redeem «rav-sheshet» w h) : ¬redeem «rav-sheshet» h w ∧ ¬(w ↔ h) := by
  unfold redeem at *
  grind

end Talmud.RelativeRedemptions
