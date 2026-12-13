import VerifiedTalmud.Catalog

namespace Talmud.LakeClassification
open Catalog

/- SOURCE: Yevamot 121a:11–13.
MODELING: Sheila reports having treated the still lake as bounded. Separate the admitted general rule from his mistaken factual classification, without treating the correction as a new decree. -/

def rule (p : Person) (openWater : Prop) (permitted : Prop) := p=«rav-shela» ∧ (openWater → ¬permitted)

def mistake (stagnant : Prop) (openWater : Prop) := stagnant → ¬openWater

theorem errorIsolated (stagnant : Prop) (openWater : Prop) : openWater → stagnant → ¬mistake stagnant openWater ∧ rule «rav-shela» openWater False := by
  unfold rule mistake at *
  grind

theorem reconstructingThePermission (stagnant : Prop) (openWater : Prop) (permitted : Prop) : rule «rav-shela» openWater permitted → permitted → ¬openWater ∧ mistake stagnant openWater := by
  unfold rule mistake at *
  grind

end Talmud.LakeClassification
