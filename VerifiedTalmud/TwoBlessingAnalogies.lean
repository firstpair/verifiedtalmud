import VerifiedTalmud.Catalog

namespace Talmud.TwoBlessingAnalogies
open Catalog
set_option autoImplicit false

def challenge (p : Person) (n s a b : Prop) := p=«rabbi-yonah» ∧ ((n ↔ ¬s) ∧ (n → a) ∧ (s → b))

theorem restrict (n s a b : Prop) (x : challenge «rabbi-yonah» n s a b) (y : ¬a) : s ∧ b ∧ ¬n := by
  unfold challenge at *
  grind

theorem ambiguity : challenge «rabbi-yonah» True False True True ∧ challenge «rabbi-yonah» False True True True := by
  unfold challenge at *
  grind

end Talmud.TwoBlessingAnalogies
