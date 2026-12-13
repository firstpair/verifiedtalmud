import VerifiedTalmud.Catalog

namespace Talmud.ThreeAlternativeExplanations
open Catalog

/- SOURCE: Makkot 23b:15–17.
MODELING: Rava gives alternatives for Judah, Samuel and Solomon. Treat an episode as independently decisive only if its proposed alternative has been excluded. Do not negate the concluding tradition. -/

def openCases (p : Person) (timing : Prop) (collective : Prop) (compassion : Prop) := p=rava ∧ timing ∧ collective ∧ compassion

def decisive (timing : Prop) (collective : Prop) (compassion : Prop) := ¬timing ∨ ¬collective ∨ ¬compassion

theorem limitOnCombinedEvidence (timing : Prop) (collective : Prop) (compassion : Prop) : openCases rava timing collective compassion ↔ ¬decisive timing collective compassion := by
  unfold openCases decisive at *
  grind

theorem effectOfSingularGrammar (timing : Prop) (collective : Prop) (compassion : Prop) : timing → compassion → (¬openCases rava timing collective compassion ↔ ¬collective) := by
  unfold openCases at *
  grind

end Talmud.ThreeAlternativeExplanations
