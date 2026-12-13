import VerifiedTalmud.Catalog

namespace Talmud.SabbathEveJourneys
open Catalog

/- SOURCE: Sukkah 44b:8–9.
MODELING: Read the two Kahana versions as applying only homeward or even homeward. Limit the comparison to home and lodging. -/

def narrow (distance : Nat) (home : Prop) := home ∧ 3<distance

def broad (distance : Nat) := 3<distance

theorem affectedJourneys (distance : Nat) (home : Prop) : broad distance ∧ ¬narrow distance home ↔ ¬home ∧ 4≤distance := by
  unfold narrow broad at *
  grind

theorem whyTheHomeAnecdoteCannotDecide (distance : Nat) (home : Prop) : home → ∀ n : Nat, (narrow (distance+n) home ↔ broad (distance+n)) := by
  unfold narrow broad at *
  grind

end Talmud.SabbathEveJourneys
