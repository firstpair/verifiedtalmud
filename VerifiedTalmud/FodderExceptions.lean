import VerifiedTalmud.Catalog

namespace Talmud.FodderExceptions
open Catalog
set_option autoImplicit false

def allowed (p : Person) (carob small : Prop) := p = «rabbi-yehudah-b-ilai» ∧ carob ∧ small

theorem mixed (c d s t : Prop) : (allowed «rabbi-yehudah-b-ilai» c s ∧ allowed «rabbi-yehudah-b-ilai» d t) ↔
    (allowed «rabbi-yehudah-b-ilai» c t ∧ allowed «rabbi-yehudah-b-ilai» d s) := by
  unfold allowed at *
  grind

theorem exchange (c d s t : Prop) : (allowed «rabbi-yehudah-b-ilai» c s ∧ ¬allowed «rabbi-yehudah-b-ilai» c t ∧ ¬allowed «rabbi-yehudah-b-ilai» d s) ↔
    c ∧ s ∧ ¬t ∧ ¬d := by
  unfold allowed at *
  grind

end Talmud.FodderExceptions
