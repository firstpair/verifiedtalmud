import VerifiedTalmud.Catalog

namespace Talmud.RegistrationWindow
open Catalog
set_option autoImplicit false

def lifeLimit (p : Person) (t s b : Nat) (w : Prop) := p=«rabbi-yitzhak-nappaha» ∧ (s≤b ∧ (w ↔ t<s))

theorem difference (t s b : Nat) (w : Prop) (x : lifeLimit «rabbi-yitzhak-nappaha» t s b w) : (¬(w ↔ t<b) ↔ s≤t ∧ t<b) ∧ (w → t<b) := by
  unfold lifeLimit at *
  grind

theorem strict (s b : Nat) (h : s<b) : lifeLimit «rabbi-yitzhak-nappaha» s s b False ∧ ¬(lifeLimit «rabbi-yitzhak-nappaha» s s b True) ∧ (∀ t : Nat, t<s → lifeLimit «rabbi-yitzhak-nappaha» t s b True) := by
  unfold lifeLimit at *
  grind

end Talmud.RegistrationWindow
