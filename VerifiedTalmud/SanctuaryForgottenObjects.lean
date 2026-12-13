import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shevuot 2:1:1. The Mishnah considers forgetting impurity or sacred status or both for consumption and entry.
MODEL: Hold initial and final awareness and the qualifying act fixed. Distinguish lapse regarding impurity from separate lapses concerning sancta and the sanctuary.
-/
namespace Talmud.SanctuaryForgottenObjects
open Catalog

def test (i s : Prop) := (i ∧ ¬s) ∨ (¬i ∧ s) ∨ (i ∧ s)

theorem criterion (i s c : Prop) :
    (test i s ∧ ¬test i c) ↔ ¬i ∧ s ∧ ¬c := by
  simp [test] at * <;> grind

theorem boundary (i s c : Prop) :
    (test i s ∧ test i c) ↔ i ∨ s ∧ c := by
  simp [test] at * <;> grind

end Talmud.SanctuaryForgottenObjects
