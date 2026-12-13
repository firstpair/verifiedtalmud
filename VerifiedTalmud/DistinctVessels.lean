import VerifiedTalmud.Catalog

namespace Talmud.DistinctVessels
open Catalog

/- SOURCE: Menachot 17a:8–9.
MODELING: Use Abaye's proposed explanation by the proper permitting act, then the objection limiting the negative inference to separate vessels. -/

def inference (p : Person) (own : Prop) (invalid : Prop) := p=abaye ∧ (invalid → own)

def weaker (own : Prop) (same : Prop) (invalid : Prop) := invalid → own ∨ same

theorem distinguishingEvidence (own : Prop) (same : Prop) (invalid : Prop) : weaker own same invalid ∧ ¬inference abaye own invalid ↔ invalid ∧ ¬own ∧ same := by
  unfold inference weaker at *
  grind

theorem evidenceFromSeparateCases (own : Prop) (same : Prop) (invalid : Prop) : ¬same → (inference abaye own invalid ↔ weaker own same invalid) := by
  unfold inference weaker at *
  grind

end Talmud.DistinctVessels
