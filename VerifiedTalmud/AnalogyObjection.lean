import VerifiedTalmud.Catalog

namespace Talmud.AnalogyObjection
open Catalog
set_option autoImplicit false

def defense (p : Person) (j r c : Prop) := p=«rav-sheshet» ∧ (j ∧ (j → ¬r) ∧ (c → ¬j))

theorem separate (j r c : Prop) (x : defense «rav-sheshet» j r c) : ¬r ∧ ¬c := by
  unfold defense at *
  grind

theorem chain (j c : Prop) : defense «rav-sheshet» j False c ↔ j ∧ ¬c := by
  unfold defense at *
  grind

end Talmud.AnalogyObjection
