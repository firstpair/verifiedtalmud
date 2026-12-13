import VerifiedTalmud.Catalog

/-!
SOURCE: Chagigah 14a:9. Pappa and the Rabbis differ over six or seven hundred orders without a fixed assignment of speakers.
MODEL: Treat the two numbers as rival totals for coverage of a collection. Do not identify them with the current six orders.
-/
namespace Talmud.MishnahOrderVariants
open Catalog

def test (v : Person) (covered : Nat) (larger : Prop) := v=«rav-pappa» ∧ (larger ∧ 700≤covered ∨ ¬larger ∧ 600≤covered)

theorem criterion (n : Nat) :
    test «rav-pappa» n False ∧ ¬test «rav-pappa» n True ↔ 600≤n ∧ n<700 := by
  simp [test] at * <;> grind

theorem boundary (n k : Nat) (_h : test «rav-pappa» n False) :
    test «rav-pappa» (n+k) True ↔ 700-n≤k := by
  simp [test] at * <;> grind

end Talmud.MishnahOrderVariants
