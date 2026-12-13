import VerifiedTalmud.Catalog

namespace Talmud.VowAnalogyBoundary
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 9:1:2.
MODELING: Apply the anonymous response within the proposed extension from ordinary vows. Treat capacity for atonement as necessary for this extension, without deciding sufficiency. -/

def analogy (ordinary : Prop) (canVow : Prop) := ordinary → canVow

def qualification (atonement : Prop) (canVow : Prop) := canVow → atonement

theorem blockedExtension (ordinary : Prop) (atonement : Prop) (canVow : Prop) : ordinary → ¬atonement → ¬(analogy ordinary canVow ∧ qualification atonement canVow) := by
  unfold analogy qualification at *
  grind

theorem unresolvedConverse (ordinary : Prop) (atonement : Prop) : (analogy ordinary True ∧ qualification atonement True) ∧ (analogy ordinary False ∧ qualification atonement False) ↔ ¬ordinary ∧ atonement := by
  unfold analogy qualification at *
  grind

end Talmud.VowAnalogyBoundary
