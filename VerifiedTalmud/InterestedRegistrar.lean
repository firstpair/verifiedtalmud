import VerifiedTalmud.Catalog

namespace Talmud.InterestedRegistrar
open Catalog
set_option autoImplicit false

def defense (p : Person) (f i c : Prop) := p=«rav-yosef-b-chiyya» ∧ ((f ∧ ¬i → c) ∧ ¬c)

theorem qualification (f i c : Prop) (h : defense «rav-yosef-b-chiyya» f i c) (k : f) : i ∧ ¬(f → c) := by
  unfold defense at *
  grind

theorem alternatives (f i : Prop) : defense «rav-yosef-b-chiyya» f i False ↔ ¬f ∨ i := by
  unfold defense at *
  grind

end Talmud.InterestedRegistrar
