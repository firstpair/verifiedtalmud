import VerifiedTalmud.Catalog

namespace Talmud.BabylonPasture
open Catalog
set_option autoImplicit false

def extension (p : Person) (a t : Nat) := p=«rav» ∧ a≤t

theorem compare (a t b : Nat) : extension «rav» a t ∧ ¬extension «rav» b t ↔ a≤t ∧ t<b := by
  unfold extension at *
  grind

theorem propagate (a t k : Nat) (h : extension «rav» a t) : extension «rav» a (t+k) ∧ (extension «rav» (a+k) t ↔ k≤t-a) := by
  unfold extension at *
  grind

end Talmud.BabylonPasture
