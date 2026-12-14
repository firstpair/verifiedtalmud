import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 8:5:2. Rabbi Meir’s restriction for a locked house is discussed through two possible routes of return.
MODEL: Test the proposed explanation by possible return via eruv or irregularly, not a ruling permitting a violation. Use the uncorrected first occurrence of Rabbi Meir’s name.
-/
namespace Talmud.LockedHouseReturnRoutes
open Catalog

def test (v : Person) (e i : Prop) := v=«rabbi-meir» ∧ ((e ∨ i))

theorem criterion (e i : Prop) :
    test «rabbi-meir» e i ∧ ¬test «rabbi-meir» e False ↔ ¬e ∧ i := by
  simp [test] at * <;> grind

theorem boundary (e i : Prop) (h : test «rabbi-meir» e i) :
    (test «rabbi-meir» False i ↔ test «rabbi-meir» e False) ↔ e ∧ i := by
  simp [test] at * <;> grind

end Talmud.LockedHouseReturnRoutes
