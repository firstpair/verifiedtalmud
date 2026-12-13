import VerifiedTalmud.Catalog

namespace Talmud.SameDayOrder
open Catalog

/- SOURCE: Menachot 5a:12–13.
MODELING: Sheshet challenges the suggestion that same-day order never matters. Compare positions of a prerequisite and a dependent act on one day, disallowing simultaneous acts. -/

def repeatNeeded (p : Person) (dependent : Nat) (prerequisite : Nat) := p=«rav-sheshet» ∧ (dependent<prerequisite)

theorem criterion (dependent : Nat) (prerequisite : Nat) (h : dependent≠prerequisite) : repeatNeeded «rav-sheshet» dependent prerequisite ↔ ¬repeatNeeded «rav-sheshet» prerequisite dependent := by
  unfold repeatNeeded at *
  grind

theorem consequence (dependent : Nat) (prerequisite : Nat) (h : repeatNeeded «rav-sheshet» dependent prerequisite) (n : Nat) : prerequisite<dependent+n ↔ prerequisite-dependent<n := by
  unfold repeatNeeded at *
  grind

end Talmud.SameDayOrder
