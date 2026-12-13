import VerifiedTalmud.Catalog

namespace Talmud.FutureHarvest
open Catalog

/- SOURCE: Kiddushin 62b:5.
MODELING: The baraita supporting Yohanan contrasts immediate separation across attached and detached produce with a declaration explicitly postponed until detachment. Assume one bed initially attached. -/

def effective (p : Person) (deferred : Prop) (harvest : Nat) (now : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (deferred ∧ harvest≤now)

theorem criterion (deferred : Prop) (harvest : Nat) (now : Nat) (h : deferred) : ¬effective «rabbi-yochanan-b-napacha» deferred harvest now ↔ now<harvest := by
  unfold effective at *
  grind

theorem consequence (harvest : Nat) (now : Nat) : effective «rabbi-yochanan-b-napacha» True harvest now ∧ ¬effective «rabbi-yochanan-b-napacha» False harvest now ↔ harvest≤now := by
  unfold effective at *
  grind

end Talmud.FutureHarvest
