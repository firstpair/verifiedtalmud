import VerifiedTalmud.Catalog

namespace Talmud.ReturnKnowledge
open Catalog

/- SOURCE: Bava Kamma 118b:5.
MODELING: Compare the two stated return criteria with restoration to the former place held as a common requirement. Leave the proposed mapping to later authorities open. -/

def place (p : Person) (restored : Prop) := p=«rabbi-yishmael-b-elisha» ∧ restored

def notice (p : Person) (restored : Prop) (aware : Prop) := p=Person.akiva ∧ restored ∧ aware

theorem onlyPointOfDispute (restored : Prop) (aware : Prop) : ¬(place «rabbi-yishmael-b-elisha» restored ↔ notice Person.akiva restored aware) ↔ restored ∧ ¬aware := by
  unfold place notice at *
  grind

theorem knowingWithoutReturn (restored : Prop) (aware : Prop) : ¬notice Person.akiva restored aware → (notice Person.akiva restored True ↔ place «rabbi-yishmael-b-elisha» restored ∧ ¬aware) := by
  unfold place notice at *
  grind

end Talmud.ReturnKnowledge
