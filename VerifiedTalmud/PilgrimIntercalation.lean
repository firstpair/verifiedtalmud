import VerifiedTalmud.Catalog

namespace Talmud.PilgrimIntercalation
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 6:8:11.
MODELING: Read Samuel bar Nahman’s qualification as a necessary threshold for the travelling diaspora ground. Use monotonically increasing route markers after departure. -/

def eligible (p : Person) (route : Nat) (river : Nat) (goal : Nat) := p=«rabbi-shmuel-b-nahmani» ∧ river≤route ∧ route<goal

theorem feasibleRoute (route : Nat) (river : Nat) (goal : Nat) : eligible «rabbi-shmuel-b-nahmani» route river goal → river<goal ∧ route-river<goal-river := by
  unfold eligible at *
  grind

theorem lastPoint (route : Nat) (river : Nat) (goal : Nat) : goal=river+1 → (eligible «rabbi-shmuel-b-nahmani» route river goal ↔ route=river) := by
  unfold eligible at *
  grind

end Talmud.PilgrimIntercalation
