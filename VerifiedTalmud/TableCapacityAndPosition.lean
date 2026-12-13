import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 3a:4-7. Rav Shmuel bar Isaac requires capacity for the table while Rav Nahman bar Isaac objects that the reported dispute may concern actual placement.
MODEL: Fix room for the occupant and position inside. Contrast a failed capacity test with the objection’s large-sukkah scenario where the table is outside. These classify issues, not final rulings.
-/
namespace Talmud.TableCapacityAndPosition
open Catalog

def test (v : Person) (c o : Prop) := v=«rabbi-shmuel-b-yitzhak» ∧ ¬c ∨ v=«rav-nahman-b-yitzhak» ∧ c ∧ o

theorem criterion (c o : Prop) :
    test «rabbi-shmuel-b-yitzhak» c o ∨ test «rav-nahman-b-yitzhak» c o ↔ ¬c ∨ o := by
  simp [test,«rabbi-shmuel-b-yitzhak»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (c o : Prop) (h : test «rav-nahman-b-yitzhak» c o) :
    ¬test «rabbi-shmuel-b-yitzhak» c o ∧ ¬test «rav-nahman-b-yitzhak» c False ∧ ¬test «rabbi-shmuel-b-yitzhak» c False := by
  simp [test,«rabbi-shmuel-b-yitzhak»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.TableCapacityAndPosition
