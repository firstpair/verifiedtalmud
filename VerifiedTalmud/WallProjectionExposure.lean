import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 30a:10. Rabbi Yohanan distinguishes projection from confinement and Rav Aha son of Rav Ika explains ordinary passage.
MODEL: Model contact with the ordinary path by positive projection beyond the wall line. Assume damage and the other prerequisites. Do not extend the unusual-contact rationale beyond the case.
-/
namespace Talmud.WallProjectionExposure
open Catalog

def test (v w : Person) (l d : Nat) := v=«rabbi-yochanan-b-napacha» ∧ w=«rav-aha-b-rav-iqa» ∧ (l<d)

theorem criterion (l d k : Nat) :
    test «rabbi-yochanan-b-napacha» «rav-aha-b-rav-iqa» l d ∧ ¬test «rabbi-yochanan-b-napacha» «rav-aha-b-rav-iqa» (l+k) d ↔ 0<d-l ∧ d-l≤k := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-aha-b-rav-iqa»] at * <;> grind

theorem boundary (l d k : Nat) :
    test «rabbi-yochanan-b-napacha» «rav-aha-b-rav-iqa» (l+k) (d+k) ↔ test «rabbi-yochanan-b-napacha» «rav-aha-b-rav-iqa» l d := by
  simp [test,«rabbi-yochanan-b-napacha»,«rav-aha-b-rav-iqa»] at * <;> grind

end Talmud.WallProjectionExposure
