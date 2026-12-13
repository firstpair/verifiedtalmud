import VerifiedTalmud.Catalog

namespace Talmud.HeavenlyDoubt
open Catalog

/- SOURCE: Bava Metzia 86a:6–9.
MODELING: Read Rabba’s final utterance as the pure answer to the heavenly dispute. Encode the two possible orders as remaining candidates. Exclude an empty evidence set. -/

def pure (p : Person) (hairFirst : Prop) (markFirst : Prop) := p=«rabbah-b-nachmani» ∧ (hairFirst ∧ (¬markFirst ∨ (hairFirst ∧ markFirst)))

theorem criterion (hairFirst : Prop) (markFirst : Prop) : pure «rabbah-b-nachmani» hairFirst markFirst ∧ ¬(hairFirst ∧ ¬markFirst) ↔ hairFirst ∧ markFirst := by
  unfold pure at *
  grind

theorem consequence (hairFirst : Prop) (markFirst : Prop) (h : markFirst) : pure «rabbah-b-nachmani» hairFirst markFirst ↔ hairFirst := by
  unfold pure at *
  grind

end Talmud.HeavenlyDoubt
