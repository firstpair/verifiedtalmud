import VerifiedTalmud.Catalog

namespace Talmud.RetainedLamb
open Catalog

/- SOURCE: Bekhorot 9b:3–4.
MODELING: In the doubtful case distinguish lifting the earlier benefit restriction from transferring ownership. Compare the stated functions as explanations of designation. -/

def judah (p : Person) (priorBan : Prop) := p=«rabbi-yehudah-b-ilai» ∧ priorBan

def shimon (p : Person) (priorBan : Prop) := p=«shimon-bar-yochai» ∧ ¬priorBan

def reason (priorBan : Prop) (removed : Prop) (transfer : Prop) := transfer ∨ (priorBan ∧ removed)

theorem noTransfer (priorBan : Prop) (removed : Prop) (transfer : Prop) : ¬transfer → reason priorBan removed transfer → judah «rabbi-yehudah-b-ilai» priorBan ∧ removed ∧ ¬shimon «shimon-bar-yochai» priorBan := by
  unfold judah shimon reason at *
  grind

theorem otherExplanationNeeded (priorBan : Prop) (removed : Prop) (transfer : Prop) : shimon «shimon-bar-yochai» priorBan → (reason priorBan removed transfer ↔ transfer) := by
  unfold shimon reason at *
  grind

end Talmud.RetainedLamb
