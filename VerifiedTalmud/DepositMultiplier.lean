import VerifiedTalmud.Catalog

namespace Talmud.DepositMultiplier
open Catalog

/- SOURCE: Bava Kamma 62b:9–11.
MODELING: Rabbi Yohanan's report for the false theft claim. Compare a qualifying sale with the simple double-payment case, allowing the two stated higher rates. -/

def payment (p : Person) (value : Nat) (due : Nat) (sold : Prop) := p=«rabbi-yochanan-b-napacha» ∧ 0<value ∧ ((¬sold ∧ due=2*value) ∨ (sold ∧ (due=4*value ∨ due=5*value)))

theorem identifyingSale (value : Nat) (due : Nat) (sold : Prop) : payment «rabbi-yochanan-b-napacha» value due sold → (sold ↔ 2*value<due) := by
  unfold payment at *
  grind

theorem forbiddenMiddle (value : Nat) (due : Nat) (sold : Prop) : payment «rabbi-yochanan-b-napacha» value due sold → due≠3*value := by
  unfold payment at *
  grind

end Talmud.DepositMultiplier
