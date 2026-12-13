import VerifiedTalmud.Catalog

namespace Talmud.HandSurface
open Catalog

/- SOURCE: Ketubot 31b:8.
MODELING: Rav Ashi’s case of receipt on the hand, with Rava’s four-by-four equivalence. Count heights in positive subdivisions of a handbreadth. Test only this route to concurrence. -/

def receives (voice premise : Person) (u height : Nat) := voice=«rav-ashi» ∧ premise=rava ∧ height<3*u

theorem step (u n : Nat) : receives «rav-ashi» rava u n ∧ ¬receives «rav-ashi» rava u (n+1) ↔ n+1=3*u := by
  unfold receives at *
  grind

theorem scale (u n : Nat) : receives «rav-ashi» rava (2*u) (2*n) ↔ receives «rav-ashi» rava u n := by
  unfold receives at *
  grind

end Talmud.HandSurface
