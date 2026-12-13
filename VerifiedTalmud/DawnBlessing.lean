import VerifiedTalmud.Catalog

namespace Talmud.DawnBlessing
open Catalog
set_option autoImplicit false

def dawn (p : Person) (d s b : Prop) := p=«rav-zera» ∧ (d ∧ s ∧ ¬b)

theorem exclude (d s b : Prop) (h : dawn «rav-zera» d s b) : ¬(s → ¬d) ∧ ¬(s → b) := by
  unfold dawn at *
  grind

theorem separate (d s b : Prop) (h : dawn «rav-zera» d s b) (k : Prop) (a : s → k) : k ∧ ¬(k → b) := by
  unfold dawn at *
  grind

end Talmud.DawnBlessing
