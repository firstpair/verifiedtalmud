import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 48a:12-15. Rabbi Meir’s jewelry ruling prompts two accounts of whether an existing loan is effective.
MODEL: Fix delivery and adequate value without a second payment. Treat continuous accrual as debt and end-only accrual as present value. Test the proposed alternative, not a final resolution.
-/
namespace Talmud.JewelryAccrualAlternatives
open Catalog

def test (v : Person) (a l : Prop) := v=«rabbi-meir» ∧ (¬a ∨ l)

theorem criterion (a l : Prop) :
    test «rabbi-meir» a l ∧ ¬l ↔ ¬a ∧ ¬l := by
  simp [test] at * <;> grind

theorem boundary (a : Prop) :
    test «rabbi-meir» a True ∧ test «rabbi-meir» a False ↔ ¬a := by
  simp [test] at * <;> grind

end Talmud.JewelryAccrualAlternatives
