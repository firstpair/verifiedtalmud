import VerifiedTalmud.Catalog

namespace Talmud.LeftReception
open Catalog
set_option autoImplicit false

def affirmed (p : Person) (r s : Prop) := p=«shimon-bar-yochai» ∧ r ∧ s

theorem parallel (r s : Prop) (x : affirmed «shimon-bar-yochai» r s) : ¬(r → ¬s) ∧ ¬(s → ¬r) := by
  unfold affirmed at *
  grind

theorem fragment (r s : Prop) (h : r) : ¬affirmed «shimon-bar-yochai» r s ↔ ¬s := by
  unfold affirmed at *
  grind

end Talmud.LeftReception
