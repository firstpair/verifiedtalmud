import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 102a:13. Rav Amram answers Rami bar Yehezkel with the width or narrow-gap rule he reports from Rav Asi.
MODEL: Use units scaled by a positive number per handbreadth. Take the controlling gap in a uniform array and assume the fixed arches are already present.
-/
namespace Talmud.BoatArchThresholds
open Catalog

def test (v j : Person) (u w g : Nat) := v=«rami-b-yechezkel» ∧ j=«rav-amram» ∧ (0<u ∧ (u≤w ∨ g<3*u))

theorem criterion (u w g : Nat) :
    test «rami-b-yechezkel» «rav-amram» u w g ∧ ¬test «rami-b-yechezkel» «rav-amram» u w (g+1) ↔ w<u ∧ g+1=3*u := by
  simp [test,«rami-b-yechezkel»,«rav-amram»] at * <;> grind

theorem boundary (u w g : Nat) :
    ¬test «rami-b-yechezkel» «rav-amram» u w g ∧ test «rami-b-yechezkel» «rav-amram» u (w+1) g ↔ w+1=u ∧ 3*u≤g := by
  simp [test,«rami-b-yechezkel»,«rav-amram»] at * <;> grind

end Talmud.BoatArchThresholds
