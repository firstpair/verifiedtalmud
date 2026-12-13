import VerifiedTalmud.Catalog

namespace Talmud.RavaRequests
open Catalog

/- SOURCE: Moed Katan 28a:16.
MODELING: Binary counts for Rava’s three named requests. Use his reported total of two grants before identifying the omitted request. -/

def grants (p : Person) (wisdom : Nat) (wealth : Nat) (humility : Nat) := p=rava ∧ wisdom≤1 ∧ wealth≤1 ∧ humility≤1 ∧ wisdom+wealth+humility=2

theorem determineMissingRequest (wisdom : Nat) (wealth : Nat) (humility : Nat) : grants rava wisdom wealth humility → (wisdom=1 ∧ wealth=1 ↔ humility=0) := by
  unfold grants at *
  grind

theorem underdeterminedTotal  : grants rava 1 0 1 ∧ grants rava 0 1 1 := by
  unfold grants at *
  grind

end Talmud.RavaRequests
