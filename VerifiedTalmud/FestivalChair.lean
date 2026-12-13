import VerifiedTalmud.Catalog

namespace Talmud.FestivalChair
open Catalog
set_option autoImplicit false

def barred (c b t s : Prop) := (c ∨ b ∧ t ∨ s)

theorem chair (b t : Prop) : barred True b t False ∧ (barred False b t False ↔ b ∧ t) := by
  unfold barred at *
  grind

theorem removal (b t s : Prop) : (barred True b t s ∧ ¬barred False b t s) ↔ ¬s ∧ (¬b ∨ ¬t) := by
  unfold barred at *
  grind

end Talmud.FestivalChair
