import VerifiedTalmud.Catalog

namespace Talmud.PresentRebuke
open Catalog

/- SOURCE: Sanhedrin 44b:1–3.
MODELING: Model Rav's ordering of Torah study above the daily offerings on an increasing scale and the choice of the greater issue as the rebuke's subject. No general scheduling rule. -/

def comparison (p : Person) (study : Nat) (offering : Nat) (priority : Nat) := p=rav ∧ offering<study ∧ (priority=study ∨ priority=offering) ∧ study≤priority

theorem uniqueSubject (study : Nat) (offering : Nat) (priority : Nat) : comparison rav study offering priority → priority=study ∧ priority≠offering := by
  unfold comparison at *
  grind

theorem requiredSeparation (study : Nat) (offering : Nat) (priority : Nat) : comparison rav study offering priority → priority≤offering+1 → study=offering+1 := by
  unfold comparison at *
  grind

end Talmud.PresentRebuke
