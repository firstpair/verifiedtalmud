import VerifiedTalmud.Catalog

namespace Talmud.FoundlingCertainties
open Catalog

/- SOURCE: Kiddushin 73a:14–17.
MODELING: Model Rava’s two certainties as jointly necessary for the cited Torah exclusion. The separate lineage standard is treated only as an additional restriction on foundlings in a definite community. -/

def excluded (p : Person) (certainStatus : Prop) (certainCommunity : Prop) := p=rava ∧ certainStatus ∧ certainCommunity

def additional (certainCommunity : Prop) (foundling : Prop) := foundling ∧ certainCommunity

theorem higherStandard (certainStatus : Prop) (certainCommunity : Prop) (foundling : Prop) : additional certainCommunity foundling ∧ ¬excluded rava certainStatus certainCommunity ↔ foundling ∧ certainCommunity ∧ ¬certainStatus := by
  unfold excluded additional at *
  grind

theorem distinguishingCertainty (certainCommunity : Prop) (foundling : Prop) : (¬additional certainCommunity foundling → (excluded rava True certainCommunity ∧ ¬excluded rava False certainCommunity ↔ certainCommunity ∧ ¬foundling)) := by
  unfold excluded additional at *
  grind

end Talmud.FoundlingCertainties
