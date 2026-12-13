import VerifiedTalmud.Catalog

namespace Talmud.TradesAndMeans
open Catalog
set_option autoImplicit false

def trade (p : Person) (poor rich : Nat → Prop) := p=«rabbi-meir» ∧ ((∀ t : Nat, poor t ∧ rich t))

theorem choice (poor rich : Nat → Prop) (h : trade «rabbi-meir» poor rich) (chosen : Nat) : ¬(rich chosen ∧ ¬poor chosen) ∧ ¬(poor chosen ∧ ¬rich chosen) := by
  unfold trade at *
  grind

theorem classification (poor rich : Nat → Prop) (h : trade «rabbi-meir» poor rich) (prediction : Nat → Prop) : ¬(∀ n : Nat, (poor n → ¬prediction n) ∧ (rich n → prediction n)) := by
  intro test
  have t := test 0
  have a := h.2 0
  grind

end Talmud.TradesAndMeans
