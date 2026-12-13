import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 106a:4-5. Rava separates the loan rationale from the deposit case but acknowledges Rav’s broader ruling.
MODEL: Model exemption after an accepted denial oath and subsequent witnesses. Rava’s narrower predicate denotes what seems reasonable to him, not a competing report of Rav’s words.
-/
namespace Talmud.OathScopeDeposit
open Catalog

def test (v : Person) (o d : Prop) := o ∧ (v=«rav» ∨ v=«rava» ∧ ¬d)

theorem criterion (o d : Prop) :
    test «rav» o d ∧ ¬test «rava» o d ↔ o ∧ d := by
  simp [test,«rav»,«rava»] at * <;> grind

theorem boundary (o d : Prop) :
    (test «rava» o d ∨ test «rava» o (¬d)) ∧ ¬(test «rava» o d ∧ test «rava» o (¬d)) ↔ test «rav» o d := by
  simp [test,«rav»,«rava»] at * <;> grind

end Talmud.OathScopeDeposit
