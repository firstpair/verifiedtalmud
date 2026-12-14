import VerifiedTalmud.Catalog

namespace Talmud.TailSkinWording
open Catalog
set_option autoImplicit false

def answer (p : Person) (k e g : Prop) := p=«rav-chisda» ∧ ((g ↔ k ∨ e))

theorem fixed (k e g : Prop) (x : answer «rav-chisda» k e g) (h : ¬e) : (g ↔ k) ∧ (¬k → ¬g) := by
  unfold answer at *
  grind

theorem choice (k e : Prop) : (answer «rav-chisda» k e True ∧ ¬(k ∧ e) ↔ k≠e) := by
  unfold answer at *
  grind

end Talmud.TailSkinWording
