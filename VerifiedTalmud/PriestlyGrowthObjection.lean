import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 22b:9. Rav Pappa tests total prohibition of growth and Abaye distinguishes moderate growth from excess.
MODEL: Test permission relative only to this clause with a variable positive bound for excess, not a prescribed measure.
-/
namespace Talmud.PriestlyGrowthObjection
open Catalog

def test (v : Person) (g x : Nat) := v=«rav-pappa» ∧ g=0 ∨ v=«abaye» ∧ g<x

theorem criterion (g x : Nat) :
    test «abaye» g x ∧ ¬test «rav-pappa» g x ↔ 0<g ∧ g<x := by
  simp [test,«rav-pappa»,«abaye»] at * <;> grind

theorem boundary (x : Nat) (h : 0<x) :
    (∀ g, test «rav-pappa» g x ↔ test «abaye» g x) ↔ x=1 := by
  constructor
  · intro k
    have q := k 1
    simp [test,«rav-pappa»,«abaye»] at q <;> omega
  · intro k g
    simp [test,«rav-pappa»,«abaye»] <;> omega

end Talmud.PriestlyGrowthObjection
