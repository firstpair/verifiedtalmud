import VerifiedTalmud.Catalog

namespace Talmud.GuaranteedProperty
open Catalog

/- SOURCE: Bava Kamma 76a:16.
MODELING: Shimon treats financial responsibility as the criterion for the disputed private-property classification. Count independent designated items. Exclude unrelated grounds. -/

def allCovered (p : Person) (liable : Nat) (free : Nat) := p=«shimon-bar-yochai» ∧ (liable=liable+free)

theorem criterion (liable : Nat) (free : Nat) : ¬allCovered «shimon-bar-yochai» liable free ↔ 0<free := by
  unfold allCovered at *
  grind

theorem consequence (liable : Nat) (free : Nat) (m n : Nat) : allCovered «shimon-bar-yochai» (liable+m) (free+n) ↔ allCovered «shimon-bar-yochai» liable free ∧ allCovered «shimon-bar-yochai» m n := by
  unfold allCovered at *
  grind

end Talmud.GuaranteedProperty
