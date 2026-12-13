import VerifiedTalmud.Catalog

namespace Talmud.SeparationAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Challah 3:5:4–5.
MODELING: Reconstruct the objection in Zeira’s exchange as an argument using exclusion for another batch to exclude separation for the mixture itself. The Mishnah supplies a positive internal case. Permitted means the cited internal case is covered. -/

def analogy (p : Person) (sameBatch : Prop) (otherBatch : Prop) := p=«rav-zera» ∧ (¬otherBatch → ¬sameBatch)

def citation (sameBatch : Prop) (permitted : Prop) := permitted ∧ (permitted → sameBatch)

theorem unwantedExternalConclusion (sameBatch : Prop) (otherBatch : Prop) (permitted : Prop) : citation sameBatch permitted → analogy «rav-zera» sameBatch otherBatch → otherBatch := by
  unfold analogy citation at *
  grind

theorem resolvingByDistinction (sameBatch : Prop) (otherBatch : Prop) (permitted : Prop) : citation sameBatch permitted → ¬otherBatch → ¬analogy «rav-zera» sameBatch otherBatch ∧ sameBatch := by
  unfold analogy citation at *
  grind

end Talmud.SeparationAnalogy
