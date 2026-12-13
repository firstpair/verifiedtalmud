import VerifiedTalmud.Catalog

namespace Talmud.StandingSection
open Catalog
set_option autoImplicit false

def stand (p : Person) (s b h : Nat) := p=«rav-yehudah-b-yechezkel» ∧ b≤s ∨ p=«rabbi-yochanan-b-napacha» ∧ h≤s

theorem gap (s b h : Nat) : (stand «rav-yehudah-b-yechezkel» s b h ∧ ¬stand «rabbi-yochanan-b-napacha» s b h) ↔ b≤s ∧ s<h := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold stand at *
  grind

theorem finish (s b h k : Nat) (x : stand «rav-yehudah-b-yechezkel» s b h) (y : ¬stand «rabbi-yochanan-b-napacha» s b h) : (stand «rabbi-yochanan-b-napacha» (s+k) b h ↔ h-s≤k) ∧ b<h := by
  have distinct : «rav-yehudah-b-yechezkel» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold stand at *
  grind

end Talmud.StandingSection
