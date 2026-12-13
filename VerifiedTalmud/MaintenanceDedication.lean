import VerifiedTalmud.Catalog

namespace Talmud.MaintenanceDedication
open Catalog

/- SOURCE: Zevachim 103a:8.
MODELING: Yannai’s exclusion in Aivu’s report. Owner denotes retention of ordinary private status, as the English interpretation explains. -/

def exceptional (p : Person) (dedicated : Prop) (priest : Prop) := p=«rabbi-yannai» ∧ (dedicated → ¬priest)

def status (dedicated : Prop) (owner : Prop) := dedicated → ¬owner

theorem combinedExclusion (dedicated : Prop) (priest : Prop) (owner : Prop) : exceptional «rabbi-yannai» dedicated priest → status dedicated owner → priest ∨ owner → ¬dedicated := by
  unfold exceptional status at *
  grind

theorem notExhaustive  : exceptional «rabbi-yannai» False False ∧ status False False ∧ exceptional «rabbi-yannai» True False := by
  unfold exceptional status at *
  grind

end Talmud.MaintenanceDedication
