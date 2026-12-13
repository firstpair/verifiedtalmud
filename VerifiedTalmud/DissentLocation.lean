import VerifiedTalmud.Catalog

namespace Talmud.DissentLocation
open Catalog

/- SOURCE: Bekhorot 23b:11–12.
MODELING: Rav’s restriction on what counts as dissent in this application to the ruling of Rabban Shimon ben Gamliel. -/

def counts (p : Person) (mishna : Prop) := p=rav ∧ mishna

def broad (mishna : Prop) (baraita : Prop) := mishna ∨ baraita

theorem outsideDisagreement (mishna : Prop) (baraita : Prop) : broad mishna baraita ∧ ¬counts rav mishna ↔ baraita ∧ ¬mishna := by
  unfold counts broad at *
  grind

theorem inferenceLimit (mishna : Prop) (baraita : Prop) : broad mishna baraita → (¬counts rav mishna ↔ ¬mishna ∧ baraita) := by
  unfold counts broad at *
  grind

end Talmud.DissentLocation
