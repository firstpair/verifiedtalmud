import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 76b:19-20. One version reports Rabbi Yohanan combining skin and flesh while Rav Nahman suggests the stricter completion reading.
MODEL: Fix a positive qualifying amount of coverage and split it into flesh and skin. The stricter reading requires flesh to predominate. The fledgling case does not settle the rule for other birds.
-/
namespace Talmud.CoveringCombinationLimits
open Catalog

def test (v : Person) (f s : Nat) := 0<f+s ∧ (v=«rabbi-yochanan-b-napacha» ∨ v=«rav-nachman-b-yaakov» ∧ s<f)

theorem criterion (f s : Nat) (h : test «rabbi-yochanan-b-napacha» f s) :
    ¬test «rav-nachman-b-yaakov» f s ↔ 2*f≤f+s := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-nachman-b-yaakov»] at * <;> grind

theorem boundary (f s k : Nat) (h : test «rabbi-yochanan-b-napacha» f s) (q : k≤s) :
    test «rav-nachman-b-yaakov» (f+k) (s-k) ↔ s< f+2*k := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-nachman-b-yaakov»] at * <;> grind

end Talmud.CoveringCombinationLimits
