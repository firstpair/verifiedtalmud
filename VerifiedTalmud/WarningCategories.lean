import VerifiedTalmud.Catalog

namespace Talmud.WarningCategories
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:6:4.
MODELING: Model the availability of the warnings only. Abun’s suggested unmarried case removes the third ground even with both relational grounds present. -/

def abun (p : Person) (married : Prop) := p=«rabbi-abun-jerusalem» ∧ ¬married

def multi (mother : Prop) (fathersWife : Prop) (married : Prop) := (mother ∧ fathersWife) ∨ (mother ∧ married) ∨ (fathersWife ∧ married)

theorem twoRemainingGrounds (mother : Prop) (fathersWife : Prop) (married : Prop) : abun «rabbi-abun-jerusalem» married → (multi mother fathersWife married ↔ mother ∧ fathersWife) := by
  unfold abun multi at *
  grind

theorem counterfactualChange (mother : Prop) (fathersWife : Prop) (married : Prop) : abun «rabbi-abun-jerusalem» married → (¬multi mother fathersWife married ∧ multi mother fathersWife True ↔ ¬(mother ↔ fathersWife)) := by
  unfold abun multi at *
  grind

end Talmud.WarningCategories
