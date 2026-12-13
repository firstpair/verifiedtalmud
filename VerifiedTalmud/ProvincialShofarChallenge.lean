import VerifiedTalmud.Catalog

namespace Talmud.ProvincialShofarChallenge
open Catalog

/- SOURCE: Chullin 84b:13–14.
MODELING: Track the Sages' proposed counterexample to a comparative priority inference. Distinguish a certain festival from uncertainty about its calendrical status, leaving the later explanation open. -/

def exampleCase (certainSabbath : Prop) (doubtFestival : Prop) := ¬certainSabbath ∧ doubtFestival

def inference (certainSabbath : Prop) (doubtFestival : Prop) := ¬certainSabbath → ¬doubtFestival

def calendar (doubtFestival : Prop) (certainFestival : Prop) := certainFestival → doubtFestival

theorem exactObstruction (certainSabbath : Prop) (doubtFestival : Prop) : exampleCase certainSabbath doubtFestival ↔ ¬inference certainSabbath doubtFestival := by
  unfold exampleCase inference at *
  grind

theorem alternativeExplanationSuffices (certainSabbath : Prop) (doubtFestival : Prop) (certainFestival : Prop) : calendar doubtFestival certainFestival → certainFestival → ¬certainSabbath → exampleCase certainSabbath doubtFestival ∧ ¬inference certainSabbath doubtFestival := by
  unfold exampleCase inference calendar at *
  grind

end Talmud.ProvincialShofarChallenge
