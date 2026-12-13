import VerifiedTalmud.Catalog

namespace Talmud.DeliveryPlace
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 2:7:1–3.
MODELING: Yohanan restricts the traveler’s case by a designated location. Treat arrival as the first eligible time and assume the other conditions satisfied. -/

def reached (p : Person) (arrival : Nat) (now : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (arrival≤now)

theorem criterion (arrival : Nat) (now : Nat) : ¬reached «rabbi-yochanan-b-napacha» (arrival+now+1) now := by
  unfold reached at *
  grind

theorem consequence (arrival : Nat) (now : Nat) : ¬reached «rabbi-yochanan-b-napacha» arrival now ∧ reached «rabbi-yochanan-b-napacha» arrival (now+1) ↔ arrival=now+1 := by
  unfold reached at *
  grind

end Talmud.DeliveryPlace
