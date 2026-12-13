import VerifiedTalmud.Catalog

namespace Talmud.EarlierGenerationalComparison
open Catalog

/- SOURCE: Shabbat 112b:8.
MODELING: Treat Zeira's two rhetorical comparisons as alternatives. Human and ordinary animal imagery are disjoint in the comparison, with no literal classification intended. -/

def report (p : Person) (angelic : Prop) (humanPast : Prop) (humanNow : Prop) (ordinary : Prop) := p=«rav-zera» ∧ (angelic → humanNow) ∧ (humanPast → ordinary)

def exclusive (humanNow : Prop) (ordinary : Prop) := ¬(humanNow ∧ ordinary)

theorem sourcesCannotCoincide (angelic : Prop) (humanPast : Prop) (humanNow : Prop) (ordinary : Prop) : report «rav-zera» angelic humanPast humanNow ordinary → exclusive humanNow ordinary → ¬(angelic ∧ humanPast) := by
  unfold report exclusive at *
  grind

theorem recoveringTheAntecedent (angelic : Prop) (humanPast : Prop) (humanNow : Prop) (ordinary : Prop) : report «rav-zera» angelic humanPast humanNow ordinary → exclusive humanNow ordinary → angelic ∨ humanPast → (humanNow ↔ angelic) := by
  unfold report exclusive at *
  grind

end Talmud.EarlierGenerationalComparison
