import VerifiedTalmud.Catalog

namespace Talmud.PurityRoutine
open Catalog
set_option autoImplicit false

def examination (p : Person) (t h b : Prop) := p=«shmuel-(amora)» ∧ ((t ↔ h) ∧ (h ↔ b))

theorem scope (t h b : Prop) (x : examination «shmuel-(amora)» t h b) : (t ↔ b) ∧ (¬t → ¬h ∧ ¬b) := by
  unfold examination at *
  grind

theorem change (t h b : Prop) (x : examination «shmuel-(amora)» t h b) : ¬examination «shmuel-(amora)» (¬t) h b ∧ examination «shmuel-(amora)» (¬t) (¬h) (¬b) := by
  unfold examination at *
  grind

end Talmud.PurityRoutine
