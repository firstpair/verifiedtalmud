import VerifiedTalmud.Catalog

namespace Talmud.DepositTrio
open Catalog
set_option autoImplicit false

def transfer (p : Person) (d t s : Prop) := p=«rav» ∧ (¬d ∧ t ∨ d ∧ s)

theorem contrast (d t s : Prop) : ¬(transfer «rav» d t s ↔ transfer «rav» (¬d) t s) ↔ ¬(t ↔ s) := by
  unfold transfer at *
  grind

theorem resolution (t s : Prop) : ¬transfer «rav» True t s ∧ transfer «rav» False t s ↔ t ∧ ¬s := by
  unfold transfer at *
  grind

end Talmud.DepositTrio
