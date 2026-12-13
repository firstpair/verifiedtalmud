import VerifiedTalmud.Catalog
/-! 20a:22–23. EXPLANATION Model half a valuation with an even amount. Rav Pappa construes the penalty as the full valuation. -/
namespace Talmud.HalfAssessment
open Catalog

def debt (p : Option Person) (unit : Nat) := if p = some «rabbi-yose-b-yehudah» then 2*unit else unit

theorem strict (u : Nat) : debt none u < debt (some «rabbi-yose-b-yehudah») u ↔ u > 0 := by
  simp [debt]; omega

theorem increment (u : Nat) :
    debt (some «rabbi-yose-b-yehudah») u - debt none u = debt none u := by simp [debt]; omega

end Talmud.HalfAssessment
