import VerifiedTalmud.Catalog

namespace Talmud.TableHospitality
open Catalog
set_option autoImplicit false

def opportunity (p : Person) (a t : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (a≤t)

theorem monotone (a t s : Nat) (h : opportunity «rabbi-yochanan-b-napacha» a t) (x : t≤s) : opportunity «rabbi-yochanan-b-napacha» a s := by
  unfold opportunity at *
  grind

theorem added (a t s : Nat) : (opportunity «rabbi-yochanan-b-napacha» a s ∧ ¬opportunity «rabbi-yochanan-b-napacha» a t) ↔ t<a ∧ a≤s := by
  unfold opportunity at *
  grind

end Talmud.TableHospitality
