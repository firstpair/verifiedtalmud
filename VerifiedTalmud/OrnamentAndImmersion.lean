import VerifiedTalmud.Catalog

namespace Talmud.OrnamentAndImmersion
open Catalog

/- SOURCE: Shabbat 64b:15.
MODELING: Read Akiva’s alternative as keeping ritual status until immersion without making that status a bar to adornment on this ground. The earlier view forbids adornment during the period. -/

def akiva (p : Person) (immersed : Prop) (status : Prop) := p=Person.akiva ∧ (status ↔ ¬immersed)

def elders (status : Prop) (adornment : Prop) := status → ¬adornment

theorem pointOfDifference (immersed : Prop) (status : Prop) (adornment : Prop) : akiva Person.akiva immersed status → (¬elders status adornment ↔ ¬immersed ∧ adornment) := by
  unfold akiva elders at *
  grind

theorem noEvidenceOfImmersion (adornment : Prop) : adornment → akiva Person.akiva False True ∧ akiva Person.akiva True False ∧ ¬elders True adornment := by
  unfold akiva elders at *
  grind

end Talmud.OrnamentAndImmersion
