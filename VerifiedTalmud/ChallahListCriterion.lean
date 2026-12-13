import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Orlah 3:7:5. Rabbi Yonah asks why hallah is omitted and receives a restriction to laws applying to both communities.
MODEL: Test only a necessary inclusion condition for this list, allowing omissions even where the condition holds.
-/
namespace Talmud.ChallahListCriterion
open Catalog

def test (v : Person) (i j m : Prop) := v=«rabbi-yonah» ∧ ((m → i ∧ j))

theorem criterion (i j : Prop) :
    test «rabbi-yonah» i j False ∧ ¬test «rabbi-yonah» i j True ↔ ¬i ∨ ¬j := by
  simp [test] at * <;> grind

theorem boundary (i m : Prop) :
    test «rabbi-yonah» i True m ∧ ¬test «rabbi-yonah» i False m ↔ i ∧ m := by
  simp [test] at * <;> grind

end Talmud.ChallahListCriterion
