import VerifiedTalmud.Catalog

/-!
SOURCE: Taanit 7b:9. Rabbah bar Rav Huna and Rav Nahman bar Yitzhak draw two distinct permissions from insolence.
MODEL: Treat the maxims as implications with a common premise. Do not infer insolence from either permission or identify a permission with a duty.
-/
namespace Talmud.InsolenceConsequences
open Catalog

def test (v w : Person) (i a b : Prop) := v=«rabbah-b-rav-huna» ∧ w=«rav-nahman-b-yitzhak» ∧ ((i → a) ∧ (i → b))

theorem criterion (i a b : Prop) (q : test «rabbah-b-rav-huna» «rav-nahman-b-yitzhak» i a b) :
    (¬(a ↔ b) → ¬i) ∧ (i → a ∧ b) := by
  simp [test,«rabbah-b-rav-huna»,«rav-nahman-b-yitzhak»] at * <;> grind

theorem boundary (i : Prop) :
    (test «rabbah-b-rav-huna» «rav-nahman-b-yitzhak» i True False ∧ test «rabbah-b-rav-huna» «rav-nahman-b-yitzhak» i False True) ↔ ¬i := by
  simp [test,«rabbah-b-rav-huna»,«rav-nahman-b-yitzhak»] at * <;> grind

end Talmud.InsolenceConsequences
