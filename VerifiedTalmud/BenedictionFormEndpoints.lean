import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 1:5:22. Rabbi Yudan distinguishes short and long forms by the opening and closing blessing.
MODEL: Restrict to the two forms as described here, with l marking the long form and o and c marking the formula in the respective positions.
-/
namespace Talmud.BenedictionFormEndpoints
open Catalog

def test (v : Person) (l o c : Prop) := v=«rabbi-yudan» ∧ (o ∧ (l ↔ c))

theorem criterion (o c : Prop) :
    (test «rabbi-yudan» True o c ∨ test «rabbi-yudan» False o c) ↔ o ∧ ¬(test «rabbi-yudan» True o c ∧ test «rabbi-yudan» False o c) := by
  simp [test] at * <;> grind

theorem boundary (l o c : Prop) (h : test «rabbi-yudan» l o c) :
    test «rabbi-yudan» (¬l) o (¬c) ∧ ¬test «rabbi-yudan» (¬l) o c := by
  simp [test] at * <;> grind

end Talmud.BenedictionFormEndpoints
