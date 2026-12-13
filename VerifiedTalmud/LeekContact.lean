import VerifiedTalmud.Catalog

namespace Talmud.LeekContact
open Catalog

/- SOURCE: Keritot 15b:3–4.
MODELING: For Shmuel’s leek distinguish water retained and water separated by wiping. Assume measurable positive units and no other source of susceptibility. -/

def susceptible (p : Person) (before retained : Nat) := p=«shmuel-(amora)» ∧ 0<before-retained

theorem compose (a b c : Nat) (h : c≤b) (k : b≤a) : susceptible «shmuel-(amora)» a c ↔ susceptible «shmuel-(amora)» a b ∨ susceptible «shmuel-(amora)» b c := by
  unfold susceptible at *
  grind

theorem dry (n : Nat) : susceptible «shmuel-(amora)» n 0 ↔ 0<n := by
  unfold susceptible at *
  grind

end Talmud.LeekContact
