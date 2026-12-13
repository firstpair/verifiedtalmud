import VerifiedTalmud.Catalog

namespace Talmud.PrayerFounders
open Catalog
set_option autoImplicit false

def assembly (p : Person) (a b : Nat) := p=«rabbi-yirmeyah» ∧ (80<a ∧ a+b=120)

theorem majority (a b : Nat) (x : assembly «rabbi-yirmeyah» a b) : b≤39 ∧ a≥2*b+3 := by
  unfold assembly at *
  grind

theorem margin (a b : Nat) (x : assembly «rabbi-yirmeyah» a b) : (a=2*b+3 ↔ a=81) ∧ (b=39 ↔ a=81) := by
  unfold assembly at *
  grind

end Talmud.PrayerFounders
