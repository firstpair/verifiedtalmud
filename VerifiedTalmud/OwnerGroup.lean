import VerifiedTalmud.Catalog

namespace Talmud.OwnerGroup
open Catalog

/- SOURCE: Bekhorot 35b:13–14.
MODELING: Test Rava's reported restriction against the proposed clarification. Outside refers to the proposed witness, inside testimony requires not being outside. -/

def eligible (p : Person) (household : Prop) := p=rava ∧ ¬household

def total (household : Prop) (outside : Prop) (allOutside : Prop) := allOutside → household → outside

theorem reconciliation (household : Prop) (outside : Prop) (allOutside : Prop) : total household outside allOutside → allOutside → ¬outside → eligible rava household := by
  unfold eligible total at *
  grind

theorem limitsOfTheSingular (household : Prop) (outside : Prop) (allOutside : Prop) : total household outside allOutside → household → ¬outside → ¬eligible rava household ∧ ¬allOutside := by
  unfold eligible total at *
  grind

end Talmud.OwnerGroup
