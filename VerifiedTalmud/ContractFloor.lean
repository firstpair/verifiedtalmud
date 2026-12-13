import VerifiedTalmud.Catalog

namespace Talmud.ContractFloor
open Catalog

/- SOURCE: Jerusalem Talmud Ketubot 4:9:1–2.
MODELING: Use Meir’s attribution and statutory floors in zuz. Assume prior partial payment, with no waiver. -/

def due (p : Person) (virgin : Bool) (paid : Nat) := if p=«rabbi-meir» then (if virgin then 200 else 100)-paid else 0

theorem full (x : Nat) : due «rabbi-meir» true x - due «rabbi-meir» false x = 100 ↔ x≤100 := by
  simp [due]; omega

theorem same (x : Nat) : due «rabbi-meir» true x = due «rabbi-meir» false x ↔ 200≤x := by
  simp [due]; omega

end Talmud.ContractFloor
