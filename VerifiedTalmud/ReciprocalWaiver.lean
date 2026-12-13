import VerifiedTalmud.Catalog

namespace Talmud.ReciprocalWaiver
open Catalog
set_option autoImplicit false

def waive (p : Person) (b e r : Prop) := p=«shmuel-(amora)» ∧ ((b ∧ e) → r) ∧ (¬(b ↔ e) → ¬r)

theorem active (b e r : Prop) (x : waive «shmuel-(amora)» b e r) (h : b ∨ e) : (r ↔ b ∧ e) ∧ (¬r ↔ ¬(b ↔ e)) := by
  unfold waive at *
  grind

theorem silent (b e : Prop) : waive «shmuel-(amora)» b e True ∧ waive «shmuel-(amora)» b e False ↔ ¬b ∧ ¬e := by
  unfold waive at *
  grind

end Talmud.ReciprocalWaiver
