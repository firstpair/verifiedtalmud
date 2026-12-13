import VerifiedTalmud.Catalog

namespace Talmud.TwoReadings
open Catalog
set_option autoImplicit false

def cover (p : Person) (a b u v : Prop) := p=«hizkiyah-b-hiyya» ∧ ((a → u) ∧ (b → v))

theorem safe (u v : Prop) : (∀ a b : Prop, (a ∨ b) → cover «hizkiyah-b-hiyya» a b u v) ↔ u ∧ v := by
  unfold cover at *
  constructor
  · intro f
    have a := f True True
    grind
  · grind

theorem drop (a b : Prop) : (cover «hizkiyah-b-hiyya» a b True True ∧ ¬cover «hizkiyah-b-hiyya» a b True False ∧ ¬cover «hizkiyah-b-hiyya» a b False True) ↔ a ∧ b := by
  unfold cover at *
  grind

end Talmud.TwoReadings
