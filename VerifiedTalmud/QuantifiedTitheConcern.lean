import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 30b:8-10. Abaye’s first explanation of quantified tithe meets an objection about designation after payment.
MODEL: Test a possible designation requiring a known quantity. Under the objection exclude misuse following payment, leaving earlier designation open. The alternate father case shifts timing rather than quantity.
-/
namespace Talmud.QuantifiedTitheConcern
open Catalog

def test (v : Person) (k e a : Prop) := v=«abaye» ∧ ((k ∧ (e ∨ a)))

theorem criterion (k e : Prop) :
    test «abaye» k e True ∧ ¬test «abaye» k e False ↔ k ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (k e a : Prop) (h : test «abaye» k e a) (q : ¬a) :
    test «abaye» k True False ∧ ¬test «abaye» False e a ∧ e := by
  simp [test] at * <;> grind

end Talmud.QuantifiedTitheConcern
