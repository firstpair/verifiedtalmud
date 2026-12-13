import VerifiedTalmud.Catalog
/-! 1:2:3. The one-hide case and the four-hide case only. Express portions in half hides. -/
namespace Talmud.PriestlyHalf
open Catalog

def share (t : Option Person) (hides halfUnits : Nat) :=
  (hides = 1 ∨ hides = 4) ∧ halfUnits = if t = some «rabi» then hides else 2

theorem reversal (n a b : Nat) (ha : share (some «rabi») n a) (hb : share none n b) :
    (a < b ↔ n = 1) ∧ (b < a ↔ n = 4) := by
  simp [share] at ha hb
  omega

theorem scaling (a b : Nat) (ha : share (some «rabi») 1 a) (hb : share (some «rabi») 4 b) :
    b = 4 * a := by
  simp [share] at ha hb
  omega

end Talmud.PriestlyHalf
