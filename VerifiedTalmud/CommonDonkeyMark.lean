import VerifiedTalmud.Catalog

namespace Talmud.CommonDonkeyMark
open Catalog

/- SOURCE: Gittin 45a:12.
MODELING: Apply the response to Abaye literally as a local assumption that all candidates share the mark. Distinguish unique identification from personal trust. -/

def report (p : Person) (candidates : Nat) (matching : Nat) := p=abaye ∧ 0<candidates ∧ matching=candidates

theorem noUniqueRecovery (candidates : Nat) (matching : Nat) : report abaye candidates matching → (matching=1 ↔ candidates≤1) := by
  unfold report at *
  grind

theorem additionalMark (candidates : Nat) (matching : Nat) : report abaye candidates matching → candidates≥2 → ∀ removed : Nat, matching=removed+1 → 0<removed ∧ removed<candidates := by
  unfold report at *
  grind

end Talmud.CommonDonkeyMark
