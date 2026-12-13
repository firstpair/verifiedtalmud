import VerifiedTalmud.Catalog

namespace Talmud.HerbMarket
open Catalog

/- SOURCE: Menachot 85a:3.
MODELING: Test Moses’ proverb against the objection that local abundance makes a delivery pointless. Take recognition as the competing reason to deliver, not a guarantee of sale. -/

def counter (p : Person) (abundance : Prop) (recognition : Prop) := p=«moses» ∧ (¬abundance ∨ recognition)

def objection (abundance : Prop) := ¬abundance

theorem disputedMarket (abundance : Prop) (recognition : Prop) : counter «moses» abundance recognition ∧ ¬objection abundance ↔ abundance ∧ recognition := by
  unfold counter objection at *
  grind

theorem noAppreciation (abundance : Prop) (recognition : Prop) : ¬recognition → (counter «moses» abundance recognition ↔ objection abundance) := by
  unfold counter objection at *
  grind

end Talmud.HerbMarket
