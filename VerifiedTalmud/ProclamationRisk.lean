import VerifiedTalmud.Catalog

namespace Talmud.ProclamationRisk
open Catalog
set_option autoImplicit false

def announcement (p : Person) (d w : Prop) := p=«rav-pappa» ∧ ¬d ∧ w

theorem separate (d w : Prop) : ¬announcement «rav-pappa» d w ↔ d ∨ ¬w := by
  unfold announcement at *
  grind

theorem contrast (w : Prop) : announcement «rav-pappa» False w ∧ ¬announcement «rav-pappa» True w ↔ w := by
  unfold announcement at *
  grind

end Talmud.ProclamationRisk
