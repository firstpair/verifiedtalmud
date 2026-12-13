import VerifiedTalmud.Catalog

namespace Talmud.VesselAttributions
open Catalog
set_option autoImplicit false

def timing (p : Person) (b e d : Nat) := p=«rebbi-abba-mari-the-brother-of-rebbi-yose» ∧ (b≤d ∧ d≤e ∧ b<e)

theorem late (b e d : Nat) (x : timing «rebbi-abba-mari-the-brother-of-rebbi-yose» b e d) : d-b + (e-d)=e-b ∧ (e-d<e-b ↔ b<d) := by
  unfold timing at *
  grind

theorem rival (b e : Nat) (h : b<e) : timing «rebbi-abba-mari-the-brother-of-rebbi-yose» b e b ∧ timing «rebbi-abba-mari-the-brother-of-rebbi-yose» b e e ∧ e-e<e-b := by
  unfold timing at *
  grind

end Talmud.VesselAttributions
