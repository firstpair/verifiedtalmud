import VerifiedTalmud.Catalog

namespace Talmud.OrdinaryHarvest
open Catalog

/- SOURCE: Chullin 137a:13–15.
MODELING: Represent Rabbi Yose's ordinary mode qualification under the proposed extension to customary uprooting or plucking. Causal connection to harvest is assumed. -/

def cutOnly (cut : Prop) := cut

def ordinary (p : Person) (cut : Prop) (uproot : Prop) (pluck : Prop) (customary : Prop) := p=«rabbi-yose-b-chalafta» ∧ (cut ∨ customary ∧ (uproot ∨ pluck))

theorem additionalMethods (cut : Prop) (uproot : Prop) (pluck : Prop) (customary : Prop) : ordinary «rabbi-yose-b-chalafta» cut uproot pluck customary ∧ ¬cutOnly cut ↔ customary ∧ (uproot ∨ pluck) ∧ ¬cut := by
  unfold cutOnly ordinary at *
  grind

theorem noncustomaryAlternative (cut : Prop) (uproot : Prop) (pluck : Prop) (customary : Prop) : ¬customary → uproot → pluck → (ordinary «rabbi-yose-b-chalafta» cut uproot pluck customary ↔ cutOnly cut) := by
  unfold cutOnly ordinary at *
  grind

end Talmud.OrdinaryHarvest
