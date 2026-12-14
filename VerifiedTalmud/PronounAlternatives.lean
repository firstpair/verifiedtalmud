import VerifiedTalmud.Catalog

namespace Talmud.PronounAlternatives
open Catalog

/- SOURCE: Makkot 10b:7–9.
MODELING: Model the alternatives as two referents for a disputed pronoun. True identifies the original actor. The first baraita preserves reference while Huna’s supporting baraita avoids repetition. -/

def sameTarget (prior : Prop) (second : Prop) := second ↔ prior

def newTarget (p : Person) (prior : Prop) (second : Prop) := p=«rav-huna» ∧ (second ↔ ¬prior)

theorem noJointReading (prior : Prop) (second : Prop) : sameTarget prior second ↔ ¬newTarget «rav-huna» prior second := by
  unfold sameTarget newTarget at *
  grind

theorem roleOfAntecedent (prior : Prop) (second : Prop) : newTarget «rav-huna» prior second → (¬second ↔ prior) := by
  unfold newTarget at *
  grind

end Talmud.PronounAlternatives
