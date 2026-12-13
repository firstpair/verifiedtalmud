import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 5:6:8. Rabbi Shammai cites an argument testing whether partial use of a second location licenses primary placement there.
MODEL: Compare the broad analogy with its restriction by completion at the altar and then the explicit exclusion. Model the argument stages only.
-/
namespace Talmud.UpperPlacementObjection
open Catalog

def test (v : Person) (a c e : Prop) := v=«rebbi-shammai» ∧ (a ∧ c ∧ ¬e)

theorem criterion (a c : Prop) :
    a ∧ ¬test «rebbi-shammai» a c False ↔ a ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (a c : Prop) :
    test «rebbi-shammai» a c False ∧ ¬test «rebbi-shammai» a c True ↔ a ∧ c := by
  simp [test] at * <;> grind

end Talmud.UpperPlacementObjection
