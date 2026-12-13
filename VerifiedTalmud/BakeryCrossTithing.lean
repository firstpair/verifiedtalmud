import VerifiedTalmud.Catalog

namespace Talmud.BakeryCrossTithing
open Catalog

/- SOURCE: Bava Metzia 56a:4.
MODELING: Use Meir's report as a permission rule for the same baker even across temperatures and molds. Examine two hypothetical restrictions independently. -/

def scope (p : Person) (sameBaker : Prop) := p=«rabbi-meir» ∧ sameBaker

def temperature (hotSource : Prop) (hotTarget : Prop) (sameBaker : Prop) := sameBaker ∧ (hotSource ↔ hotTarget)

def mold (sameMold : Prop) (sameBaker : Prop) := sameBaker ∧ sameMold

theorem commonOverrestriction (hotSource : Prop) (hotTarget : Prop) (sameMold : Prop) (sameBaker : Prop) : scope «rabbi-meir» sameBaker ∧ ¬temperature hotSource hotTarget sameBaker ∧ ¬mold sameMold sameBaker ↔ sameBaker ∧ ¬(hotSource ↔ hotTarget) ∧ ¬sameMold := by
  unfold scope temperature mold at *
  grind

theorem distinguishingRestrictions (hotSource : Prop) (hotTarget : Prop) (sameMold : Prop) (sameBaker : Prop) : scope «rabbi-meir» sameBaker → sameMold → (¬(temperature hotSource hotTarget sameBaker ↔ mold sameMold sameBaker) ↔ ¬(hotSource ↔ hotTarget)) := by
  unfold scope temperature mold at *
  grind

end Talmud.BakeryCrossTithing
