import VerifiedTalmud.Catalog

namespace Talmud.RestingWaterLiability
open Catalog

/- SOURCE: Bava Kamma 6a:21–24.
MODELING: Test two preliminary pit analogies against the permission objection. Restrict to resting discharges in the given domain. No final liability is inferred. -/

def common (moving : Prop) (abandoned : Prop) := ¬moving ∧ abandoned

def broad (p : Person) (moving : Prop) := p=«shmuel-(amora)» ∧ ¬moving

def survives (moving : Prop) (abandoned : Prop) (permitted : Prop) := ¬moving ∧ abandoned ∧ ¬permitted

theorem disputedExtension (moving : Prop) (abandoned : Prop) : broad «shmuel-(amora)» moving ∧ ¬common moving abandoned ↔ ¬moving ∧ ¬abandoned := by
  unfold common broad at *
  grind

theorem permissionObjection (moving : Prop) (abandoned : Prop) (permitted : Prop) : common moving abandoned → (broad «shmuel-(amora)» moving ∧ ¬survives moving abandoned permitted ↔ permitted) := by
  unfold common broad survives at *
  grind

end Talmud.RestingWaterLiability
