import VerifiedTalmud.Catalog

namespace Talmud.FinalNail
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 9:4:1–2.
MODELING: For Huna’s last nail condition index completion by the last of a positive number of ordered operations. Assume the rights aspect is met. -/

def complete (p : Person) (steps done : Nat) := p=«rav-huna» ∧ steps≤done

theorem edge (s d : Nat) : ¬complete «rav-huna» s d ∧ complete «rav-huna» s (d+1) ↔ s=d+1 := by
  unfold complete at *
  grind

theorem remaining (s d n : Nat) : complete «rav-huna» s (d+n) ↔ s-d≤n := by
  unfold complete at *
  grind

end Talmud.FinalNail
