import VerifiedTalmud.Catalog

namespace Talmud.DirectionalStipulation
open Catalog
set_option autoImplicit false

def stipulation (p : Person) (e w : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((e ∨ w) ∧ ¬(e ∧ w))

theorem localize (e w : Prop) (h : stipulation «rabbi-yehudah-b-ilai» e w) : (e ↔ ¬w) ∧ (w ↔ ¬e) := by
  unfold stipulation at *
  grind

theorem whyBoth (e w : Prop) (a : e ∨ w) : (¬stipulation «rabbi-yehudah-b-ilai» e w ↔ e ∧ w) := by
  unfold stipulation at *
  grind

end Talmud.DirectionalStipulation
