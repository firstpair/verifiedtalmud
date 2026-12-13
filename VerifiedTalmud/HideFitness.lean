import VerifiedTalmud.Catalog

namespace Talmud.HideFitness
open Catalog
set_option autoImplicit false

def hide (p : Person) (f l s : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((l → s) ∧ (s → f))

theorem attached (f l s : Prop) (x : hide «rabbi-yehudah-b-ilai» f l s) (y : ¬f) : ¬s ∧ ¬l := by
  unfold hide at *
  grind

theorem limit (f s : Prop) : (hide «rabbi-yehudah-b-ilai» f True s ∧ hide «rabbi-yehudah-b-ilai» f False s) ↔ f ∧ s := by
  unfold hide at *
  grind

end Talmud.HideFitness
