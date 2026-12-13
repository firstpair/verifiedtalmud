import VerifiedTalmud.Catalog

namespace Talmud.SacredTransfer
open Catalog
set_option autoImplicit false

def path (p : Person) (g v j : Prop) := p=«rav-pappa» ∧ ((g → v) ∧ (v → j))

theorem pass (g v j : Prop) (x : path «rav-pappa» g v j) (h : g) : j ∧ ¬(v → ¬j) := by
  unfold path at *
  grind

theorem limits : path «rav-pappa» False True True ∧ path «rav-pappa» False False True := by
  unfold path at *
  grind

end Talmud.SacredTransfer
