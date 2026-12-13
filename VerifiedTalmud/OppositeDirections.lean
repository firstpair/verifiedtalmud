import VerifiedTalmud.Catalog

namespace Talmud.OppositeDirections
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 4:5:4–5.
MODELING: Project two opposite locations and their shared prayer target to one axis. Facing denotes a point ahead of the worshipper. Apply the same orientation in standing and ruined states under the respective expositions. Exclude inability to orient. -/

def direction (place : Nat) (target : Nat) (facing : Nat) := (place<target → place<facing) ∧ (target<place → facing<place)

def standing (p : Person) (place : Nat) (target : Nat) (facing : Nat) (built : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (built → ((place<target → place<facing) ∧ (target<place → facing<place)))

def ruin (p : Person) (place : Nat) (target : Nat) (facing : Nat) (built : Prop) := p=«rabbi-abun-jerusalem» ∧ (¬built → ((place<target → place<facing) ∧ (target<place → facing<place)))

theorem commonRequirement (place : Nat) (target : Nat) (facing : Nat) (built : Prop) : standing «rabbi-yehoshua-b-levi» place target facing built ∧ ruin «rabbi-abun-jerusalem» place target facing built ↔ direction place target facing := by
  unfold direction standing ruin at *
  grind

theorem convergence (a : Nat) (b t x y : Nat) : a<t → t<b → direction a t x → direction b t y → a<x ∧ y<b := by
  unfold direction at *
  grind

end Talmud.OppositeDirections
