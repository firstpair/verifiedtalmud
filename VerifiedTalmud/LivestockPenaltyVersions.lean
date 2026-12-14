import VerifiedTalmud.Catalog

namespace Talmud.LivestockPenaltyVersions
open Catalog
set_option autoImplicit false

def within (p : Person) (v c : Nat) (h : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((h ∧ c≤100*v) ∨ (¬h ∧ c≤10*v))

theorem between (v c : Nat) : (within «rabbi-shimon-b-lakish» v c True ∧ ¬within «rabbi-shimon-b-lakish» v c False ↔ 10*v<c ∧ c≤100*v) := by
  unfold within at *
  grind

theorem edge (v : Nat) (k : 0<v) : within «rabbi-shimon-b-lakish» v (10*v+1) True ∧ ¬within «rabbi-shimon-b-lakish» v (10*v+1) False := by
  unfold within at *
  grind

end Talmud.LivestockPenaltyVersions
