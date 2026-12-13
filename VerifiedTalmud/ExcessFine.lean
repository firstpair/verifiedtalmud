import VerifiedTalmud.Catalog

namespace Talmud.ExcessFine
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 5:6:2.
MODELING: For values no higher than thirty compare the all-fine reading with charging as fine only the excess. Assume admission recovers the nonfine balance. -/

def balance (penalty : Nat) (pay : Nat) := pay+penalty=30

def excess (value : Nat) (penalty : Nat) := value≤30 ∧ penalty=30-value

theorem recovery (value : Nat) (penalty : Nat) (pay : Nat) : balance penalty pay → excess value penalty → pay=value := by
  unfold balance excess at *
  grind

theorem coincidence (value : Nat) (penalty : Nat) : excess value penalty → (penalty=30 ↔ value=0) := by
  unfold excess at *
  grind

end Talmud.ExcessFine
