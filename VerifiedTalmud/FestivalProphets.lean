import VerifiedTalmud.Catalog

namespace Talmud.FestivalProphets
open Catalog
set_option autoImplicit false

def slot (p : Person) (a m : Prop) := p=«rav» ∧ (¬a → ¬m)

theorem scope (a m : Prop) (x : slot «rav» a m) (a1 : m) : a ∧ ¬(m → ¬a) := by
  unfold slot at *
  grind

theorem morning (g m : Prop) (h : g) (x : slot «rav» False m) : ¬(g → m) ∧ ¬m := by
  unfold slot at *
  grind

end Talmud.FestivalProphets
