import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 133a:8. Reish Lakish gives priority to satisfying both commandments whenever possible.
MODEL: Under the stated conflict model admissibility of a course by fulfillment of the positive duty and preservation of the prohibition whenever a compatible course exists. Consider the effect of another available performer.
-/
namespace Talmud.PositiveDutyAlternatives
open Catalog

def test (v : Person) (p n a : Prop) := v=«rabbi-shimon-b-lakish» ∧ (p ∧ (a → n))

theorem criterion (p n a : Prop) :
    test «rabbi-shimon-b-lakish» p n a ∧ ¬test «rabbi-shimon-b-lakish» p n True ↔ p ∧ ¬n ∧ ¬a := by
  simp [test] at * <;> grind

theorem boundary (p n a : Prop) (h : test «rabbi-shimon-b-lakish» p n a) :
    test «rabbi-shimon-b-lakish» p True a ∧ (¬test «rabbi-shimon-b-lakish» p False a ↔ a) := by
  simp [test] at * <;> grind

end Talmud.PositiveDutyAlternatives
