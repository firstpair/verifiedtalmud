import VerifiedTalmud.Catalog

namespace Talmud.SquareBenefit
open Catalog

/- SOURCE: Bava Kamma 21b:3.
MODELING: In Meir’s square and roadside distinction compare the amount paid under benefit and damage, assuming positive difference only where stated. -/

def squareBenefit (p : Person) (side : Prop) (benefit : Nat) (damage : Nat) (award : Nat) := p=«rabbi-meir» ∧ ((side ∧ award=damage) ∨ (¬side ∧ award=benefit))

theorem criterion (benefit : Nat) (damage : Nat) (award : Nat) : squareBenefit «rabbi-meir» True benefit damage award ∧ squareBenefit «rabbi-meir» False benefit damage award ↔ benefit=damage ∧ award=benefit := by
  unfold squareBenefit at *
  grind

theorem consequence (side : Prop) (benefit : Nat) (damage : Nat) (award : Nat) (h : squareBenefit «rabbi-meir» side benefit damage award) (k : benefit<damage) : award>benefit ↔ side := by
  unfold squareBenefit at *
  grind

end Talmud.SquareBenefit
