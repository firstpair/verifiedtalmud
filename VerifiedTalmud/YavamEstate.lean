import VerifiedTalmud.Catalog

namespace Talmud.YavamEstate
open Catalog
set_option autoImplicit false

def estate (p : Person) (f y i : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (y ∧ (i ↔ ¬f))

theorem noCondition (f y i : Prop) (x : estate «rabbi-yehudah-b-ilai» f y i) : (y ∧ ¬i ↔ f) := by
  unfold estate at *
  grind

theorem survival (f y i : Prop) (x : estate «rabbi-yehudah-b-ilai» f y i) : estate «rabbi-yehudah-b-ilai» (¬f) y (¬i) ∧ ¬estate «rabbi-yehudah-b-ilai» (¬f) y i := by
  unfold estate at *
  grind

end Talmud.YavamEstate
