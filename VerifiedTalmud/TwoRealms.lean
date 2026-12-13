import VerifiedTalmud.Catalog

namespace Talmud.TwoRealms
open Catalog

/- SOURCE: Sanhedrin 99b:10.
MODELING: Alexandri’s teaching as a conditional with a joint consequence. No converse assumed. -/

def teaching (p : Person) (studies : Prop) (pureMotive : Prop) (above : Prop) (below : Prop) := p=«rabbi-alexandri» ∧ (studies ∧ pureMotive → above ∧ below)

theorem splitConsequence (studies : Prop) (pureMotive : Prop) (above : Prop) (below : Prop) : teaching «rabbi-alexandri» studies pureMotive above below → (above ↔ ¬below) → ¬(studies ∧ pureMotive) := by
  unfold teaching at *
  grind

theorem missingMotive (studies : Prop) (pureMotive : Prop) (above : Prop) (below : Prop) : studies → (¬above ∨ ¬below) → (teaching «rabbi-alexandri» studies pureMotive above below ↔ ¬pureMotive) := by
  unfold teaching at *
  grind

end Talmud.TwoRealms
