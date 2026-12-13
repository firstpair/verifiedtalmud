import VerifiedTalmud.Catalog

namespace Talmud.CalendarDeference
open Catalog
set_option autoImplicit false

def correct (p : Person) (k r : Prop) := p=«rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» ∧ (¬k ∨ r)

theorem route (k r : Prop) : (¬ correct «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» k r) ↔ k ∧ ¬r := by
  unfold correct at *
  grind

theorem uneven (k a b : Prop) : (correct «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» k a ∧ ¬ correct «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» k b) ↔ k ∧ a ∧ ¬b := by
  unfold correct at *
  grind

end Talmud.CalendarDeference
