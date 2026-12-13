import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 6:6:1. Rabbi Meir requires an oath for five admitted out of ten laden vines while the Sages apply the land exclusion.
MODEL: Test numerical partial admission under his classification, assuming other conditions satisfied.
-/
namespace Talmud.LoadedVineAdmission
open Catalog

def test (v : Person) (c a : Nat) := v=«rabbi-meir» ∧ (0<a ∧ a<c)

theorem criterion (c a : Nat) (h : test «rabbi-meir» c a) :
    test «rabbi-meir» c (c-a) ∧ (a=c-a ↔ c=2*a) := by
  simp [test] at * <;> grind

theorem boundary (a : Nat) :
    test «rabbi-meir» 10 a ∧ a=10-a ↔ a=5 := by
  simp [test] at * <;> grind

end Talmud.LoadedVineAdmission
