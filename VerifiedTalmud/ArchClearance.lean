import VerifiedTalmud.Catalog
/-! 11b:5–6. GEOMETRY Model Abaye’s minimum leg and total heights as necessary conditions, leaving width to a separate test. -/
namespace Talmud.ArchClearance
open Catalog

def candidate (p : Person) (leg curve : Nat) := p = «abaye» ∧ 3 ≤ leg ∧ 10 ≤ leg+curve

theorem needed (l c : Nat) : candidate «abaye» l c ↔ 3 ≤ l ∧ 10-l ≤ c := by
  simp [candidate]; omega

theorem independent : ¬ candidate «abaye» 2 8 ∧ ¬ candidate «abaye» 3 6 ∧
    candidate «abaye» 3 7 := by unfold candidate; decide

end Talmud.ArchClearance
