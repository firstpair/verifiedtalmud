import VerifiedTalmud.Catalog

namespace Talmud.ValleySamples
open Catalog
set_option autoImplicit false

def sources (p : Person) (b g s : Prop) := p=«shimon-bar-yochai» ∧ (b ∨ g ∨ s)

theorem extension (b g s : Prop) : (sources «shimon-bar-yochai» b g s ∧ ¬b) ↔ ¬b ∧ (g ∨ s) := by
  unfold sources at *
  grind

theorem comparison (b g s : Prop) : (sources «shimon-bar-yochai» b g s ∧ ¬sources «shimon-bar-yochai» b g False) ↔ ¬b ∧ ¬g ∧ s := by
  unfold sources at *
  grind

end Talmud.ValleySamples
