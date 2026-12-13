import VerifiedTalmud.Catalog

namespace Talmud.ThreeLossImages
open Catalog

/- SOURCE: Sanhedrin 22a:19.
MODELING: Keep distinct the homiletic implications for darkness, shortened steps and failing counsel. No converse or empirical claim. -/

def darkness (p : Person) (bereaved : Prop) (dark : Prop) := p=«rabbi-alexandri» ∧ (bereaved → dark)

def stride (bereaved : Prop) (steps : Prop) := bereaved → steps

def advice (p : Person) (bereaved : Prop) (counsel : Prop) := p=«rabbi-abahu» ∧ (bereaved → counsel)

theorem sharedPremise (bereaved : Prop) (dark : Prop) (steps : Prop) (counsel : Prop) : darkness «rabbi-alexandri» bereaved dark → stride bereaved steps → advice «rabbi-abahu» bereaved counsel → ¬(dark ∧ steps ∧ counsel) → ¬bereaved := by
  unfold darkness stride advice at *
  grind

theorem separateImages (bereaved : Prop) (dark : Prop) (steps : Prop) (counsel : Prop) : darkness «rabbi-alexandri» bereaved dark ∧ advice «rabbi-abahu» bereaved counsel ∧ ¬stride bereaved steps ↔ bereaved ∧ dark ∧ counsel ∧ ¬steps := by
  unfold darkness stride advice at *
  grind

end Talmud.ThreeLossImages
