import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 19a:3. Rava objects to reproaching witnesses after a signature that the court would have advised.
MODEL: Model the ordinary life-saving case and the stated exceptions as constraints on advice. Prohibit reproach for following that advice, without deciding independent document validity.
-/
namespace Talmud.CoercionAdviceConsistency
open Catalog

def test (v : Person) (d e a r : Prop) := v=«rava» ∧ ((d ∧ ¬e → a) ∧ (a → ¬r))

theorem criterion (d e a r : Prop) (h : test «rava» d e a r) (q : d) (k : r) :
    e ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (d e a r : Prop) (h : test «rava» d e a r) :
    test «rava» d e (¬a) r ↔ (¬d ∨ e) ∧ ¬r := by
  simp [test] at * <;> grind

end Talmud.CoercionAdviceConsistency
