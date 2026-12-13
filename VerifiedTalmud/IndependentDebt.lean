import VerifiedTalmud.Catalog

namespace Talmud.IndependentDebt
open Catalog
set_option autoImplicit false

def inference (p : Person) (d s r : Prop) := p=«rabbi-yirmeyah» ∧ ((d → s) ∧ (r → d))

theorem premise (d s r : Prop) (x : inference «rabbi-yirmeyah» d s r) (h : ¬s) : ¬d ∧ ¬r := by
  unfold inference at *
  grind

theorem qualification (s r : Prop) : (inference «rabbi-yirmeyah» True s r ∨ inference «rabbi-yirmeyah» False s r) ↔ (r → s) := by
  unfold inference at *
  grind

end Talmud.IndependentDebt
