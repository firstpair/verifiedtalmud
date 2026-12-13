import VerifiedTalmud.Catalog

namespace Talmud.FutureGenerations
open Catalog

/- SOURCE: Sanhedrin 110b:4.
MODELING: Joshua ben Korha’s reading of gathering the pious across generations. Represent only the future application of the opening phrase. -/

def future (p : Person) (righteous : Prop) (later : Prop) (included : Prop) := p=«rabbi-yehoshua-b-korha» ∧ (later → righteous → included)

def presentOnly (later : Prop) (included : Prop) := included → ¬later

theorem temporalClash (righteous : Prop) (later : Prop) (included : Prop) : future «rabbi-yehoshua-b-korha» righteous later included → later → righteous → ¬presentOnly later included := by
  unfold future presentOnly at *
  grind

theorem needInstance (righteous : Prop) (later : Prop) (included : Prop) : future «rabbi-yehoshua-b-korha» righteous later included → presentOnly later included → later → ¬righteous := by
  unfold future presentOnly at *
  grind

end Talmud.FutureGenerations
