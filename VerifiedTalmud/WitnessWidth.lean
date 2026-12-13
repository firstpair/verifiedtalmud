import VerifiedTalmud.Catalog

namespace Talmud.WitnessWidth
open Catalog
set_option autoImplicit false

def limit (p : Person) (d h w : Nat) := (p=«rabbi-shimon-b-elazar» ∧ d≤h) ∨ (p=«rabbi-dostai-b-yehuda» ∧ d≤w)

theorem gap (d h w : Nat) : (limit «rabbi-shimon-b-elazar» d h w ∧ ¬limit «rabbi-dostai-b-yehuda» d h w) ↔ w<d ∧ d≤h := by
  have distinct : «rabbi-shimon-b-elazar» ≠ «rabbi-dostai-b-yehuda» := by decide
  unfold limit at *
  grind

theorem equivalent (h w : Nat) : (∀ d, limit «rabbi-shimon-b-elazar» d h w ↔ limit «rabbi-dostai-b-yehuda» d h w) ↔ h=w := by
  have distinct : «rabbi-shimon-b-elazar» ≠ «rabbi-dostai-b-yehuda» := by decide
  unfold limit at *
  constructor
  · intro t
    have x := t h
    have y := t w
    grind
  · grind

end Talmud.WitnessWidth
