import VerifiedTalmud.Catalog

namespace Talmud.RegrowthObjection
open Catalog

/- SOURCE: Chullin 57b:8–9.
MODELING: Model Rabbi Yehuda's classification and the counterargument in the report about Shimon ben Halafta. Test an extra premise ruling out improvement in the very feature at issue, leaving general improvement open. -/

def classification (p : Person) (lost : Prop) (invalid : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (lost → invalid)

def observation (p : Person) (lost : Prop) (improves : Prop) (sameFeature : Prop) := p=«shimon-b-chalafta» ∧ lost ∧ improves ∧ sameFeature

def bridge (invalid : Prop) (improves : Prop) (sameFeature : Prop) := invalid → ¬(improves ∧ sameFeature)

theorem requiredPremise (lost : Prop) (invalid : Prop) (improves : Prop) (sameFeature : Prop) : classification «rabbi-yehudah-b-ilai» lost invalid → observation «shimon-b-chalafta» lost improves sameFeature → ¬bridge invalid improves sameFeature := by
  unfold classification observation bridge at *
  grind

theorem generalImprovementInsufficient (lost : Prop) (invalid : Prop) (improves : Prop) (sameFeature : Prop) : lost → invalid → improves → (classification «rabbi-yehudah-b-ilai» lost invalid ∧ bridge invalid improves sameFeature ↔ ¬sameFeature) := by
  unfold classification bridge at *
  grind

end Talmud.RegrowthObjection
