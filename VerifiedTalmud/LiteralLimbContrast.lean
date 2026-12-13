import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shekalim 7:2:4. Rabbi Crispus cites Rabbi Yose son of Rabbi Hanina in arguing from the literal permission of cuts to the status of limbs.
MODEL: Track the argument for a full carrion classification. Let c be literal permission of cuts, p parallel force of both clauses, and l full liability on the limb side. The analogy is a premise, not a general rule.
-/
namespace Talmud.LiteralLimbContrast
open Catalog

def test (v w : Person) (c p l : Prop) := v=«rebbi-crispus» ∧ w=«rabbi-yose-b-chanina» ∧ ((p → (c ↔ l)))

theorem criterion (c p : Prop) :
    test «rebbi-crispus» «rabbi-yose-b-chanina» c p True ∧ ¬test «rebbi-crispus» «rabbi-yose-b-chanina» c p False ↔ c ∧ p := by
  simp [test,«rebbi-crispus»,«rabbi-yose-b-chanina»] at * <;> grind

theorem boundary (c l : Prop) :
    test «rebbi-crispus» «rabbi-yose-b-chanina» c False l ∧ ¬test «rebbi-crispus» «rabbi-yose-b-chanina» c True l ↔ ¬(c ↔ l) := by
  simp [test,«rebbi-crispus»,«rabbi-yose-b-chanina»] at * <;> grind

end Talmud.LiteralLimbContrast
