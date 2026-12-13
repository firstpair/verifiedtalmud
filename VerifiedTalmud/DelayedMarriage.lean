import VerifiedTalmud.Catalog

namespace Talmud.DelayedMarriage
open Catalog
set_option autoImplicit false

def age (p : Person) (y m : Nat) (o : Prop) := p=«rav-chisda» ∧ (40≤y ∧ y≤m ∧ (40≤m → ¬o))

theorem exceptional (y m : Nat) (o : Prop) (x : age «rav-chisda» y m o) : ¬o ∧ m≥40 ∧ ¬(m<20) := by
  unfold age at *
  grind

theorem margin (y m k : Nat) (o : Prop) (x : age «rav-chisda» y m o) : age «rav-chisda» (y+k) (m+k) o ∧ (m=40 → y=40) := by
  unfold age at *
  grind

end Talmud.DelayedMarriage
