import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 117b:13-15. Rava contrasts his public-prayer formulation with the day-based practice of the elders of Pumbedita.
MODEL: Test only whether Israel is named. Include mention with the seasons as positive. Compare Rava’s argument rather than a final ruling.
-/
namespace Talmud.PrayerKiddushFormula
open Catalog

def test (v : Person) (r p f : Prop) := v=«rava» ∧ (f ∨ (r ∧ p))

theorem criterion (p f : Prop) :
    test «rava» True p f ∧ ¬test «rava» False p f ↔ p ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (r p f : Prop) (q : test «rava» r p f) :
    test «rava» r (¬p) f ↔ f := by
  simp [test] at * <;> grind

end Talmud.PrayerKiddushFormula
