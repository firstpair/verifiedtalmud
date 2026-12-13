import VerifiedTalmud.Catalog

namespace Talmud.PassageUnderPartition
open Catalog

/- SOURCE: Shabbat 101a:4–5.
MODELING: Compare a proposed objection based on any passage with Ashi's distinction between fish and goats. Hold the other conditions for projection fixed. -/

def obstacle (goats : Prop) (fish : Prop) := goats ∨ fish

def relevant (p : Person) (goats : Prop) := p=«rav-ashi» ∧ goats

theorem boatObjection (goats : Prop) (fish : Prop) : obstacle goats fish ∧ ¬relevant «rav-ashi» goats ↔ fish ∧ ¬goats := by
  unfold obstacle relevant at *
  grind

theorem sharedCases (goats : Prop) : ¬(obstacle goats False ↔ obstacle goats True) ↔ ¬relevant «rav-ashi» goats := by
  unfold obstacle relevant at *
  grind

end Talmud.PassageUnderPartition
