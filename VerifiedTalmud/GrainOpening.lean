import VerifiedTalmud.Catalog

namespace Talmud.GrainOpening
open Catalog
set_option autoImplicit false

def opening (p : Person) (f g n : Prop) := p=«rav-dimi» ∧ ((g ↔ ¬f) ∧ n)

theorem shared (g n : Prop) : (opening «rav-dimi» True g n ∨ opening «rav-dimi» False g n) ↔ n := by
  unfold opening at *
  grind

theorem classify (f g n : Prop) (x : opening «rav-dimi» f g n) : (¬g ↔ f) ∧ ¬opening «rav-dimi» (¬f) g n := by
  unfold opening at *
  grind

end Talmud.GrainOpening
