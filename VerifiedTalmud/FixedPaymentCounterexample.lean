import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 40a:9. Abaye challenges Rabbi Zeira’s objection to a uniform fifty payment by comparing the fixed thirty.
MODEL: Model the objection as a demand d for different totals where underlying values differ. Compare application to the fifty case with additions x and y and to two fixed thirties. Let u demand uniform application across the two legal categories. Abaye’s counterexample tests this extension, not the actual payment rule.
-/
namespace Talmud.FixedPaymentCounterexample
open Catalog

def test (v w : Person) (d u : Prop) (x y : Nat) := v=«rav-zera» ∧ w=«abaye» ∧ ((d → 50+x≠50+y) ∧ (d ∧ u → (30:Nat)≠30))

theorem criterion (d u : Prop) (x y : Nat) (h : test «rav-zera» «abaye» d u x y) (k : d) :
    x≠y ∧ ¬u := by
  simp [test,«rav-zera»,«abaye»] at * <;> grind

theorem boundary (x y : Nat) :
    test «rav-zera» «abaye» True False x y ∧ ¬test «rav-zera» «abaye» True True x y ↔ x≠y := by
  simp [test,«rav-zera»,«abaye»] at * <;> grind

end Talmud.FixedPaymentCounterexample
