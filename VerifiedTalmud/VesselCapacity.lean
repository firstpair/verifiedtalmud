import VerifiedTalmud.Catalog

namespace Talmud.VesselCapacity
open Catalog
set_option autoImplicit false

def vessels (p : Person) (a b : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ (a+b=100 ∧ a≤60 ∧ b≤60)

theorem limits (a b : Nat) (x : vessels «rebbi-yose-b-rebbu-abun» a b) : 40≤a ∧ 40≤b ∧ (a=60 ↔ b=40) := by
  unfold vessels at *
  grind

theorem transfer (k : Nat) : (vessels «rebbi-yose-b-rebbu-abun» (50+k) (50-k) ↔ k≤10) ∧ (k=10 → 50+k=60 ∧ 50-k=40) := by
  unfold vessels at *
  grind

end Talmud.VesselCapacity
