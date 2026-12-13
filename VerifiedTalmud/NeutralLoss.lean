import VerifiedTalmud.Catalog

namespace Talmud.NeutralLoss
open Catalog

/- SOURCE: Jerusalem Talmud Shevuot 8:4:2.
MODELING: Rabbi’s supporting case concerns a false description that neither helps nor hurts financially. Compare assessed payments before and after the account without equating an owner’s demand for the original with money. -/

def neutral (p : Person) (before : Nat) (afterValue : Nat) := p=«rabi» ∧ (before=afterValue)

theorem criterion (before : Nat) (afterValue : Nat) (k : Nat) : neutral «rabi» (before+k) (afterValue+k) ↔ neutral «rabi» before afterValue := by
  unfold neutral at *
  grind

theorem consequence (before : Nat) (afterValue : Nat) (k : Nat) (h : neutral «rabi» before afterValue) : neutral «rabi» before (afterValue+k) ↔ k=0 := by
  unfold neutral at *
  grind

end Talmud.NeutralLoss
