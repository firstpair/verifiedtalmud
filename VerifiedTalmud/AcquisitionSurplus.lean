import VerifiedTalmud.Catalog

namespace Talmud.AcquisitionSurplus
open Catalog

/- SOURCE: Bava Metzia 47b:9–10.
MODELING: Test Lakish’s argument for the acquisition phrase under Johanan’s exclusion of land. Extra denotes language left unexplained by that exclusion. -/

def land (p : Person) (exclusion : Prop) := p=«rabbi-yochanan-b-napacha» ∧ exclusion

def derivation (p : Person) (exclusion : Prop) (extra : Prop) (pull : Prop) := p=«rabbi-shimon-b-lakish» ∧ (exclusion ∧ extra → pull)

theorem missingExplanation (exclusion : Prop) (extra : Prop) (pull : Prop) : land «rabbi-yochanan-b-napacha» exclusion → derivation «rabbi-shimon-b-lakish» exclusion extra pull → ¬pull → ¬extra := by
  unfold land derivation at *
  grind

theorem scope (exclusion : Prop) (extra : Prop) : land «rabbi-yochanan-b-napacha» exclusion → ¬extra → derivation «rabbi-shimon-b-lakish» exclusion extra True ∧ derivation «rabbi-shimon-b-lakish» exclusion extra False := by
  unfold land derivation at *
  grind

end Talmud.AcquisitionSurplus
