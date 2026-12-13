import VerifiedTalmud.Catalog

namespace Talmud.NotchCustom
open Catalog
set_option autoImplicit false

def proper (p : Person) (b a h : Prop) := p=«shimon-bar-yochai» ∧ ((b ↔ a) ∧ h)

theorem custom (b a : Prop) : (proper «shimon-bar-yochai» b a True ∧ ¬ proper «shimon-bar-yochai» b a False) ↔ (b ↔ a) := by
  unfold proper at *
  grind

theorem relocation (b a h : Prop) (x : proper «shimon-bar-yochai» b a h) : ¬ proper «shimon-bar-yochai» (¬b) a h ∧ proper «shimon-bar-yochai» (¬b) (¬a) h := by
  unfold proper at *
  grind

end Talmud.NotchCustom
