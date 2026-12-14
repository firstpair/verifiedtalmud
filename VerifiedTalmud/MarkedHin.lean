import VerifiedTalmud.Catalog

namespace Talmud.MarkedHin
open Catalog

/- SOURCE: Bava Batra 86b:5–6.
MODELING: Use integral log marks through twelve, one sela per completed log. Compare successive acquisition with a hypothetical all-at-once pricing model. -/

def marked (delivered : Nat) (due : Nat) := delivered≤12 ∧ due=delivered

def whole (delivered : Nat) (due : Nat) := (delivered<12 ∧ due=0) ∨ (delivered=12 ∧ due=12)

theorem agreementEndpoints (delivered : Nat) (due : Nat) : marked delivered due → (whole delivered due ↔ delivered=0 ∨ delivered=12) := by
  unfold marked whole at *
  grind

theorem completionCost (delivered : Nat) (due : Nat) : marked delivered due → due+(12-delivered)=12 := by
  unfold marked at *
  grind

end Talmud.MarkedHin
