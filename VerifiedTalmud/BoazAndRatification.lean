import VerifiedTalmud.Catalog

namespace Talmud.BoazAndRatification
open Catalog

/- SOURCE: Makkot 23b:8–10.
MODELING: Track the second proof text as the additional premise supporting heavenly approval of Boaz's greeting. Distinguish use from ratification in Joshua ben Levi's report. -/

def practice (p : Person) (boazGreeting : Prop) := p=«boaz» ∧ boazGreeting

def parallel (p : Person) (boazGreeting : Prop) (heavenlyParallel : Prop) (ratified : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (boazGreeting ∧ heavenlyParallel → ratified)

theorem whyAnotherVerse (boazGreeting : Prop) (heavenlyParallel : Prop) : practice «boaz» boazGreeting → (parallel «rabbi-yehoshua-b-levi» boazGreeting heavenlyParallel False ↔ ¬heavenlyParallel) := by
  unfold practice parallel at *
  grind

theorem evidentialAsymmetry (boazGreeting : Prop) (heavenlyParallel : Prop) (ratified : Prop) : practice «boaz» boazGreeting → heavenlyParallel → parallel «rabbi-yehoshua-b-levi» boazGreeting heavenlyParallel ratified → ratified ∧ parallel «rabbi-yehoshua-b-levi» boazGreeting False ratified := by
  unfold practice parallel at *
  grind

end Talmud.BoazAndRatification
