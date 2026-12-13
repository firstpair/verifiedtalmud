import VerifiedTalmud.Catalog

namespace Talmud.FineCounterexamples
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 1:2:5.
MODELING: Yudan’s two objections compare 200 zuz without a fine and a maneh with one. Use 100 zuz per maneh. Neither example resolves all marriage settlement categories. -/

def examples (p : Person) (amount : Nat) (fine : Prop) := p=«rabbi-yudan» ∧ ((¬fine ∧ amount=200) ∨ (fine ∧ amount=100))

theorem noFineCounterexample (amount : Nat) (fine : Prop) : examples «rabbi-yudan» amount fine → ¬fine → 0<amount := by
  unfold examples at *
  grind

theorem reverseOrder (amount : Nat) (other : Nat) : examples «rabbi-yudan» amount True → examples «rabbi-yudan» other False → amount+100=other := by
  unfold examples at *
  grind

end Talmud.FineCounterexamples
