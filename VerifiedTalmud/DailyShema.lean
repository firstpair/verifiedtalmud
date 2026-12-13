import VerifiedTalmud.Catalog

namespace Talmud.DailyShema
open Catalog
set_option autoImplicit false

def reciting (p : Person) (m e f : Prop) := p=«shimon-bar-yochai» ∧ (m ∧ e → f)

theorem contrary (m e f : Prop) (x : reciting «shimon-bar-yochai» m e f) (y : ¬f) : (m → ¬e) ∧ (e → ¬m) := by
  unfold reciting at *
  grind

theorem missing (m e : Prop) (x : ¬m ∨ ¬e) : reciting «shimon-bar-yochai» m e True ∧ reciting «shimon-bar-yochai» m e False := by
  unfold reciting at *
  grind

end Talmud.DailyShema
