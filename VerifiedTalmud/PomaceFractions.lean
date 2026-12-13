import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 96b:5. Rava distinguishes the water-recovery assumptions at three and a half jugs. Compare :4 and :6.
MODEL: Half-jugs scaled by a positive integer. Apply the three-parts-water test to this disputed case only.
-/
namespace Talmud.PomaceFractions
open Catalog

def strong (v : Person) (water total : Nat) :=
  v=«rava» ∧ water≤3*(total-water)

theorem threshold (u w : Nat) (h : w≤7*u) :
    strong «rava» w (7*u) ↔ 4*w≤21*u := by
  simp [strong]; omega

theorem versions (u : Nat) (p : 0<u) :
    ¬strong «rava» (6*u) (7*u) ∧ strong «rava» (5*u) (7*u) := by
  simp [strong]; omega

theorem loss (u k : Nat) (h : k≤6*u) :
    strong «rava» (6*u-k) (7*u) ↔ 3*u≤4*k := by
  simp [strong]; omega

end Talmud.PomaceFractions
