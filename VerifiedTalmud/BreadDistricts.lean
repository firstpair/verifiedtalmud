import VerifiedTalmud.Catalog

namespace Talmud.BreadDistricts
open Catalog
set_option autoImplicit false

def bread (p : Person) (c a m s : Prop) := p=«rav» ∧ (((c ∨ a) → m ∧ s))

theorem failure (c a m s : Prop) (x : bread «rav» c a m s) (h : ¬m ∨ ¬s) : ¬c ∧ ¬a := by
  unfold bread at *
  grind

theorem redundant (m s : Prop) : (bread «rav» True False m s ∧ bread «rav» False True m s) ↔ bread «rav» True True m s := by
  unfold bread at *
  grind

end Talmud.BreadDistricts
