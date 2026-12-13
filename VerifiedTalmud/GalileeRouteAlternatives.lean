import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 76b:2. Abaye distinguishes immediate arrival in Galilee from thirty days of absence on the road.
MODEL: Use completed days at evaluation, with return blocking the absence branch only. Both conditions are sufficient within this reading.
-/
namespace Talmud.GalileeRouteAlternatives
open Catalog

def test (v : Person) (g r : Prop) (d : Nat) := v=«abaye» ∧ (g ∨ 30≤d ∧ ¬r)

theorem criterion (g r : Prop) (d : Nat) :
    test «abaye» g r (d+1) ∧ ¬test «abaye» g r d ↔ ¬g ∧ ¬r ∧ d=29 := by
  simp [test] at * <;> grind

theorem boundary (g : Prop) (d : Nat) :
    test «abaye» g False d ∧ test «abaye» g True d ↔ g := by
  simp [test] at * <;> grind

end Talmud.GalileeRouteAlternatives
