import VerifiedTalmud.Catalog

namespace Talmud.FourCubitsPromise
open Catalog

/- SOURCE: Ketubot 111a:20.
MODELING: Test only the antecedent of Yohanan’s assurance. Count a continuous walk inside the Land, excluding any portion outside it. -/

def qualifies (p : Person) (walked : Nat) := p=«rabbi-yochanan-b-napacha» ∧ walked≥4

theorem distanceDeficit (walked : Nat) (more : Nat) : qualifies «rabbi-yochanan-b-napacha» (walked+more) ↔ 4-walked≤more := by
  unfold qualifies at *
  grind

theorem crossingBoundary (walked : Nat) (outside : Nat) : walked+outside≥4 ∧ ¬qualifies «rabbi-yochanan-b-napacha» walked ↔ walked<4 ∧ outside≥4-walked := by
  unfold qualifies at *
  grind

end Talmud.FourCubitsPromise
