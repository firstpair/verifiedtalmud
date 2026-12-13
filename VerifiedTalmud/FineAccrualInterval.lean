import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 4:1:6. Rabbi Jonah dates the fine from the initial event while Rabbi Yose dates it from the end.
MODEL: Treat these as alternative onset times only. Do not equate liability with inheritance or collection.
-/
namespace Talmud.FineAccrualInterval
open Catalog

def test (v : Person) (f : Prop) (i j t : Nat) := v=«rabbi-yonah» ∧ (i≤j ∧ ((f ∧ i≤t) ∨ (¬f ∧ j≤t)))

theorem criterion (i j t : Nat) :
    test «rabbi-yonah» True i j t ∧ ¬test «rabbi-yonah» False i j t ↔ i≤t ∧ t<j := by
  simp [test] at * <;> grind

theorem boundary (i j t : Nat) (h : test «rabbi-yonah» True i j t) :
    test «rabbi-yonah» False i j t ↔ j-i≤t-i := by
  simp [test] at * <;> grind

end Talmud.FineAccrualInterval
