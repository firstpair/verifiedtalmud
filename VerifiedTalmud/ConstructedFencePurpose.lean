import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 4:2:7. Zeira distinguishes a purpose-made symbolic fence from an incidental roof edge. Abbahu separates discussion from practical instruction.
MODEL: Test whether the distinction can support a conclusion at the specified level. Do not equate a theoretical answer with authorization to instruct.
-/
namespace Talmud.ConstructedFencePurpose
open Catalog

def test (v : Person) (suitable intended practical : Prop) := suitable ∧ intended ∧ (v=«rav-zera» ∨ v=«rabbi-abahu» ∧ ¬practical)

theorem criterion (s i p : Prop) :
    test «rav-zera» s i p ∧ ¬test «rabbi-abahu» s i p ↔ s ∧ i ∧ p := by
  simp [test,«rav-zera»,«rabbi-abahu»] at * <;> grind

theorem boundary (s i p : Prop) :
    ¬test «rav-zera» s i p ∧ ¬test «rabbi-abahu» s i p ↔ ¬s ∨ ¬i := by
  simp [test,«rav-zera»,«rabbi-abahu»] at * <;> grind

end Talmud.ConstructedFencePurpose
