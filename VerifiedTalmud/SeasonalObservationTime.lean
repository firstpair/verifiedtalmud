import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 55b:12. The answer to Rabbah bar bar Ḥana gives two seasonal cases with the same full observation interval.
MODEL: Compare time and recorded recovery only, assuming the corresponding seasonal setup. No biological inference.
-/
namespace Talmud.SeasonalObservationTime
open Catalog

def test (v : Person) (start observed : Nat) (recovered : Prop) := v=«rabbah-bar-bar-chanah» ∧ start+24=observed ∧ recovered

theorem criterion (s t : Nat) (r : Prop) (_h : test «rabbah-bar-bar-chanah» s t r) :
    r ∧ t-s=24 := by
  simp [test] at * <;> grind

theorem boundary (s t a b : Nat) (r : Prop) (_h : test «rabbah-bar-bar-chanah» s t r) :
    test «rabbah-bar-bar-chanah» (s+a) (t+b) r ↔ a=b := by
  simp [test] at * <;> grind

end Talmud.SeasonalObservationTime
