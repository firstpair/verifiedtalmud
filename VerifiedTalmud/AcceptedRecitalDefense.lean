import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 100a:1-2. An accepted public recital blocks the proposed corruption defense and leaves Rav Huna’s explanation.
MODEL: Track only the two responses in this exchange. Let a stand for accepting the recital as reliable and b for maintaining the difficulty. Keep the alternative reporter attribution open.
-/
namespace Talmud.AcceptedRecitalDefense
open Catalog

def test (v : Person) (a b r : Prop) := v=«rav-huna» ∧ ((b → r ∨ ¬a))

theorem criterion (a b : Prop) :
    (test «rav-huna» a b True ∧ ¬test «rav-huna» a b False) ↔ a ∧ b := by
  simp [test] at * <;> grind

theorem boundary (a b r : Prop) (h : test «rav-huna» a b r) (q : ¬r) :
    ¬(a ∧ b) ∧ (test «rav-huna» True b r ↔ ¬b) := by
  simp [test] at * <;> grind

end Talmud.AcceptedRecitalDefense
