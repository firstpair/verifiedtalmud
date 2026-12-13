import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 8a:7. Rav Shmuel bar Yitzhak’s demolition case faces a duty-of-care objection even under the suggested nighttime qualification.
MODEL: Track whether the specific objection survives rather than any final liability. Assume the raised duty holds in daylight and let n indicate whether it persists at night.
-/
namespace Talmud.DemolitionTimeObjection
open Catalog

def test (v : Person) (r d n : Prop) := v=«rabbi-shmuel-b-yitzhak» ∧ (r ∧ (d ∨ n))

theorem criterion (r d : Prop) :
    test «rabbi-shmuel-b-yitzhak» r d True ∧ ¬test «rabbi-shmuel-b-yitzhak» r d False ↔ r ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (r n : Prop) :
    test «rabbi-shmuel-b-yitzhak» r True n ∧ ¬test «rabbi-shmuel-b-yitzhak» r False n ↔ r ∧ ¬n := by
  simp [test] at * <;> grind

end Talmud.DemolitionTimeObjection
