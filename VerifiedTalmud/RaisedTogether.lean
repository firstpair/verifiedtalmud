import VerifiedTalmud.Catalog

namespace Talmud.RaisedTogether
open Catalog

/- SOURCE: Bava Kamma 55a:8–9.
MODELING: For a pair from the three birds, compare the mixed-kind result reported by Resh Lakish with the rejected suggestion that being raised together proves one kind. Assume a single kind excludes the mixed-kind prohibition. -/

def classification (p : Person) (sameSpecies : Prop) (prohibited : Prop) := p=«rabbi-shimon-b-lakish» ∧ prohibited ∧ (sameSpecies → ¬prohibited)

def suggestion (sameSpecies : Prop) (raised : Prop) := raised → sameSpecies

theorem effectOfSharedUpbringing (sameSpecies : Prop) (raised : Prop) (prohibited : Prop) : classification «rabbi-shimon-b-lakish» sameSpecies prohibited → (¬suggestion sameSpecies raised ↔ raised) := by
  unfold classification suggestion at *
  grind

theorem failureOfAnAlternativeTest (sameSpecies : Prop) (raised : Prop) (prohibited : Prop) : raised → suggestion sameSpecies raised → ¬classification «rabbi-shimon-b-lakish» sameSpecies prohibited := by
  unfold classification suggestion at *
  grind

end Talmud.RaisedTogether
