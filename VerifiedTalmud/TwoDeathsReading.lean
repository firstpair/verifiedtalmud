import VerifiedTalmud.Catalog

namespace Talmud.TwoDeathsReading
open Catalog

/- SOURCE: Sanhedrin 110b:2.
MODELING: Encode Akiva's division of the two clauses between this world and the next. Death there is taken to exclude a share in the homiletic reading, with no such entailment from earthly death alone. -/

def two (p : Person) (endsHere : Prop) (deathThere : Prop) := p=Person.akiva ∧ endsHere ∧ deathThere

def bridge (deathThere : Prop) (share : Prop) := deathThere → ¬share

theorem conclusionNeedsTheSecondRole (endsHere : Prop) (deathThere : Prop) (share : Prop) : two Person.akiva endsHere deathThere → bridge deathThere share → ¬share := by
  unfold two bridge at *
  grind

theorem earthlyDeathCannotSubstitute (endsHere : Prop) : endsHere → bridge False True ∧ bridge False False ∧ ¬two Person.akiva endsHere False := by
  unfold two bridge at *
  grind

end Talmud.TwoDeathsReading
