import VerifiedTalmud.Catalog

namespace Talmud.ApparentBenefit
open Catalog

/- SOURCE: Horayot 10b:17.
MODELING: Read the saying reported from Rabbi Shimon bar Yohai as rebutting inference from an apparent favor to real benefit. Assume real benefit and harm in this evaluation exclude one another. -/

def report (p : Person) (wicked : Prop) (righteous : Prop) (apparent : Prop) (harmful : Prop) := p=«shimon-bar-yochai» ∧ (wicked ∧ righteous ∧ apparent → harmful)

def exclusive (beneficial : Prop) (harmful : Prop) := ¬(beneficial ∧ harmful)

theorem rebuttal (wicked : Prop) (righteous : Prop) (apparent : Prop) (beneficial : Prop) (harmful : Prop) : report «shimon-bar-yochai» wicked righteous apparent harmful → exclusive beneficial harmful → wicked → righteous → apparent → ¬beneficial := by
  unfold report exclusive at *
  grind

theorem whatBenefitWouldRefute (wicked : Prop) (righteous : Prop) (apparent : Prop) (beneficial : Prop) (harmful : Prop) : beneficial → exclusive beneficial harmful → (report «shimon-bar-yochai» wicked righteous apparent harmful ↔ ¬wicked ∨ ¬righteous ∨ ¬apparent) := by
  unfold report exclusive at *
  grind

end Talmud.ApparentBenefit
