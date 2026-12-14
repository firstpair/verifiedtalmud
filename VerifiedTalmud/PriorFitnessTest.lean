import VerifiedTalmud.Catalog

namespace Talmud.PriorFitnessTest
open Catalog

/- SOURCE: Zevachim 83b:10.
MODELING: Model the proposed irrelevance of earlier qualification for the already included disqualified class. Compare a prior-fitness requirement without assigning the abbreviated speaker. -/

def unqualified (included : Prop) (retain : Prop) := included → retain

def narrow (included : Prop) (prior : Prop) (retain : Prop) := included ∧ prior → retain

theorem missingHistory (included : Prop) (prior : Prop) (retain : Prop) : narrow included prior retain ∧ ¬unqualified included retain ↔ included ∧ ¬prior ∧ ¬retain := by
  unfold unqualified narrow at *
  grind

theorem evidenceFromAQualifiedItem (included : Prop) (prior : Prop) (retain : Prop) : included → prior → (unqualified included retain ↔ narrow included prior retain) ∧ (unqualified included (¬retain) ↔ narrow included prior (¬retain)) := by
  unfold unqualified narrow at *
  grind

end Talmud.PriorFitnessTest
