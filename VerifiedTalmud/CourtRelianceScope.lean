import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 87b:14-15. The offering exemption for reliance on a marriage ruling is limited to the conduct authorized.
MODEL: Fix the erroneous permission setting and compare whether the court actually authorized the conduct. No model of other penalties or marital status.
-/
namespace Talmud.CourtRelianceScope
open Catalog

def test (c m : Prop) := ¬(c ∧ m)

theorem criterion (c m : Prop) :
    test c m ∧ ¬test True m ↔ ¬c ∧ m := by
  simp [test] at * <;> grind

theorem boundary (c m : Prop) :
    test c m ∧ test (¬c) m ↔ ¬m := by
  simp [test] at * <;> grind

end Talmud.CourtRelianceScope
