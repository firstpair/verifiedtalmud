import VerifiedTalmud.Catalog

namespace Talmud.DaughterMaintenance
open Catalog

/- SOURCE: Ketubot 53b:2–4.
MODELING: Rav's shorter reading is contrasted with Levi's, retaining the two agreed endpoints. Do not resolve Yosef's ambiguous wording. -/

def shorter (p : Person) (grown : Prop) (married : Prop) (betrothed : Prop) := p=rav ∧ ¬grown ∧ ¬married ∧ ¬betrothed

def longer (grown : Prop) (married : Prop) := ¬grown ∧ ¬married

theorem scopeOfDispute (grown : Prop) (married : Prop) (betrothed : Prop) : ¬(shorter rav grown married betrothed ↔ longer grown married) ↔ betrothed ∧ ¬grown ∧ ¬married := by
  unfold shorter longer at *
  grind

theorem sharedCutoff (grown : Prop) (married : Prop) (betrothed : Prop) : ¬shorter rav grown married betrothed ∧ ¬longer grown married ↔ grown ∨ married := by
  unfold shorter longer at *
  grind

end Talmud.DaughterMaintenance
