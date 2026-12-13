import VerifiedTalmud.Catalog

namespace Talmud.PreparationDirection
open Catalog

/- SOURCE: Beitzah 6b:1–2.
MODELING: Test presumed preparation in the two stated directions only. The answer adds former dog food to possible human use where now suitable. Yehuda's prior carcass test is used for the dog side. -/

def humanRoute (human : Prop) (dog : Prop) (laterEdible : Prop) := laterEdible ∧ (human ∨ dog)

def dogRoute (p : Person) (dog : Prop) := p=«rabbi-yehudah-b-ilai» ∧ dog

theorem oneDirectionalExtension (human : Prop) (dog : Prop) (laterEdible : Prop) : ¬human → (humanRoute human dog laterEdible ∧ dogRoute «rabbi-yehudah-b-ilai» dog ↔ laterEdible ∧ dog) := by
  unfold humanRoute dogRoute at *
  grind

theorem converseFails (human : Prop) (dog : Prop) (laterEdible : Prop) : humanRoute human dog laterEdible ∧ ¬dogRoute «rabbi-yehudah-b-ilai» dog ↔ laterEdible ∧ human ∧ ¬dog := by
  unfold humanRoute dogRoute at *
  grind

end Talmud.PreparationDirection
