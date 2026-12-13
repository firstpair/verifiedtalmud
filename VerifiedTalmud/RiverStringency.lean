import VerifiedTalmud.Catalog

namespace Talmud.RiverStringency
open Catalog
set_option autoImplicit false

def policy (p : Person) (g s i : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((g → s) ∧ (s → i))

theorem practice (s i : Prop) (x : policy «rabbi-yehudah-b-ilai» True s i) : i ∧ policy «rabbi-yehudah-b-ilai» False s i := by
  unfold policy at *
  grind

theorem dispute (s i : Prop) : (policy «rabbi-yehudah-b-ilai» False s i ∧ ¬policy «rabbi-yehudah-b-ilai» True s i) ↔ ¬s := by
  unfold policy at *
  grind

end Talmud.RiverStringency
