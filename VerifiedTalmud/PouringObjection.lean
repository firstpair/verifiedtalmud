import VerifiedTalmud.Catalog

namespace Talmud.PouringObjection
open Catalog

/- SOURCE: Jerusalem Talmud Maasrot 1:4:11.
MODELING: Use Jonah’s vessel evidence and the proposed absorption explanation. The brass objection tests whether absorption alone can explain both precedents. -/

def evidence (p : Person) (pottery : Prop) (brass : Prop) := p=«rabbi-yonah» ∧ pottery ∧ brass

def explanation (pottery : Prop) (brass : Prop) (absorbPot : Prop) (absorbBrass : Prop) := (pottery → absorbPot) ∧ (brass → absorbBrass)

theorem metalObjection (pottery : Prop) (brass : Prop) (absorbPot : Prop) (absorbBrass : Prop) : evidence «rabbi-yonah» pottery brass → ¬absorbBrass → ¬explanation pottery brass absorbPot absorbBrass := by
  unfold evidence explanation at *
  grind

theorem doubleBurden (pottery : Prop) (brass : Prop) (absorbPot : Prop) (absorbBrass : Prop) : evidence «rabbi-yonah» pottery brass → (explanation pottery brass absorbPot absorbBrass ↔ absorbPot ∧ absorbBrass) := by
  unfold evidence explanation at *
  grind

end Talmud.PouringObjection
