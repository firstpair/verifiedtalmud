import VerifiedTalmud.Catalog

/-!
SOURCE: Nedarim 49b:4. Rav Huna reports Rav’s ascending comparisons for eating porridge.
MODEL: Interpret the two all-the-more expressions as a strict ranking on an integer scale within the three reported cases only.
-/
namespace Talmud.PorridgePreferenceChain
open Catalog

def test (v w : Person) (x y z : Nat) := v=«rav» ∧ w=«rav-huna» ∧ (x<y ∧ y<z)

theorem criterion (x y z : Nat) (h : test «rav» «rav-huna» x y z) :
    z≥x+2 ∧ y-x≤z-x-1 := by
  simp [test,«rav»,«rav-huna»] at * <;> omega

theorem boundary (x y z : Nat) (h : test «rav» «rav-huna» x y z) :
    z=x+2 ↔ y=x+1 ∧ z=y+1 := by
  simp [test,«rav»,«rav-huna»] at * <;> omega

end Talmud.PorridgePreferenceChain
