import VerifiedTalmud.Catalog

namespace Talmud.CovenantPreference
open Catalog

/- SOURCE: Jerusalem Talmud Peah 2:4:7.
MODELING: Samuel bar Nahman’s inference from the covenant proof. Distinguish the existence of both media from oral preference. -/

def both (oral : Prop) (written : Prop) := oral ∧ written

def bridge (p : Person) (oral : Prop) (covenant : Prop) (preferred : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ (oral ∧ covenant → preferred)

theorem covenantApplication (oral : Prop) (written : Prop) (covenant : Prop) (preferred : Prop) : both oral written → bridge «rabbi-shmuel-b-nahmani» oral covenant preferred → covenant → preferred := by
  unfold both bridge at *
  grind

theorem premiseSensitivity (oral : Prop) (written : Prop) (covenant : Prop) (preferred : Prop) : both oral written → ¬preferred → (bridge «rabbi-shmuel-b-nahmani» oral covenant preferred ↔ ¬covenant) := by
  unfold both bridge at *
  grind

end Talmud.CovenantPreference
