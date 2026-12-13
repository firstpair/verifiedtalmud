import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 1:1:18. Rabbi Levi adds one properly observed Sabbath to the discussion of one day of repentance.
MODEL: Compare the promises as sufficient conditions for the stated immediate outcome. Let r and s mark the two conditions. Treat their conjunction as a comparison without claiming either is necessary.
-/
namespace Talmud.SingleSabbathPromise
open Catalog

def test (v : Person) (r s a : Prop) := v=«rabbi-levi» ∧ ((s → a) ∧ (r → a))

theorem criterion (r s : Prop) :
    (test «rabbi-levi» r s False ↔ ¬(r ∨ s)) ∧ test «rabbi-levi» r s True := by
  simp [test] at * <;> grind

theorem boundary (r s a : Prop) :
    ((r → a) ∧ ¬test «rabbi-levi» r s a) ↔ ¬r ∧ s ∧ ¬a := by
  simp [test] at * <;> grind

end Talmud.SingleSabbathPromise
