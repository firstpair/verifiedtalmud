import VerifiedTalmud.Catalog

namespace Talmud.AshesDay
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 1:8:2.
MODELING: Yohanan places removal of ashes at the start of the next service day. Compare assignments by service beginning and by dawn, under the assumption that service begins earlier. -/

def newDay (p : Person) (start : Nat) (dawn : Nat) (now : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (start<dawn ∧ start≤now)

theorem criterion (start : Nat) (dawn : Nat) (now : Nat) : newDay «rabbi-yochanan-b-napacha» start dawn now ∧ now<dawn ↔ start≤now ∧ now<dawn := by
  unfold newDay at *
  grind

theorem consequence (start : Nat) (dawn : Nat) (now : Nat) (n : Nat) : newDay «rabbi-yochanan-b-napacha» (start+n) (dawn+n) (now+n) ↔ newDay «rabbi-yochanan-b-napacha» start dawn now := by
  unfold newDay at *
  grind

end Talmud.AshesDay
