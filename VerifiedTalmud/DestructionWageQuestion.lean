import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 5:1:6. Rabbi Yirmeya asks whether destroying libation wine also bars the wage.
MODEL: Compare a ban on any paid involvement with a narrower one excluding destructive work. Model only the question, without choosing a ruling.
-/
namespace Talmud.DestructionWageQuestion
open Catalog

def test (v : Person) (p d n : Prop) := v=«rabbi-yirmeyah» ∧ (p ∧ (n → ¬d))

theorem criterion (p d : Prop) :
    test «rabbi-yirmeyah» p d False ∧ ¬test «rabbi-yirmeyah» p d True ↔ p ∧ d := by
  simp [test] at * <;> grind

theorem boundary (p n : Prop) :
    (test «rabbi-yirmeyah» p True n ↔ test «rabbi-yirmeyah» p False n) ↔ ¬p ∨ ¬n := by
  simp [test] at * <;> grind

end Talmud.DestructionWageQuestion
