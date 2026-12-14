import VerifiedTalmud.Catalog

namespace Talmud.EarlierCompletion
open Catalog

/- SOURCE: Shevuot 17b:3–4.
MODELING: Finite times in the explanation of Huna's case. Compare the acceleration rationale with requiring that completion otherwise be impossible. -/

def service (p : Person) (usual : Nat) (reduced : Nat) := p=«rav-huna» ∧ reduced<usual

theorem positiveSaving (usual : Nat) (reduced : Nat) : service «rav-huna» usual reduced ↔ 0<usual-reduced := by
  unfold service at *
  grind

theorem equalDelays (usual : Nat) (reduced : Nat) : ∀ n : Nat, service «rav-huna» (usual+n) (reduced+n) ↔ service «rav-huna» usual reduced := by
  unfold service at *
  grind

end Talmud.EarlierCompletion
