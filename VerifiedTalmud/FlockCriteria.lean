import VerifiedTalmud.Catalog

namespace Talmud.FlockCriteria
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 5:2:10.
MODELING: Model the two refinements of the flock argument reported by Johanan. Hold other objections aside and test source species rather than an actual ritual. -/

def broad (p : Person) (fromFlock : Prop) := p=«rabbi-yochanan-b-napacha» ∧ fromFlock

def narrow (fromFlock : Prop) (cattle : Prop) (ramOnly : Prop) := fromFlock ∧ ¬cattle ∧ ¬ramOnly

theorem twoCounterexamples (fromFlock : Prop) (cattle : Prop) (ramOnly : Prop) : broad «rabbi-yochanan-b-napacha» fromFlock ∧ ¬narrow fromFlock cattle ramOnly ↔ fromFlock ∧ (cattle ∨ ramOnly) := by
  unfold broad narrow at *
  grind

theorem independentFilters  : broad «rabbi-yochanan-b-napacha» True ∧ ¬narrow True False True ∧ ¬narrow True True False ∧ narrow True False False := by
  unfold broad narrow at *
  grind

end Talmud.FlockCriteria
