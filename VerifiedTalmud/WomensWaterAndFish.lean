import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 11b:4. Rav Avira describes equal portions of water and small fish and two pots.
MODEL: Use equal measures by volume for the two ingredients in each draw, with no assumptions about nutrition or the sizes of individual fish.
-/
namespace Talmud.WomensWaterAndFish
open Catalog

def test (v : Person) (t w f : Nat) := v=«rav-avira» ∧ (t=w+f ∧ w=f)

theorem criterion (t w f : Nat) (h : test «rav-avira» t w f) :
    t=2*f ∧ ¬∃ n : Nat, t=2*n+1 := by
  simp [test] at * <;> grind

theorem boundary (t w f a b c : Nat) (h : test «rav-avira» t w f) (q : test «rav-avira» a b c) :
    test «rav-avira» (t+a) (w+b) (f+c) ∧ (t<a ↔ f<c) := by
  simp [test] at * <;> grind

end Talmud.WomensWaterAndFish
