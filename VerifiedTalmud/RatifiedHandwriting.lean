import VerifiedTalmud.Catalog

namespace Talmud.RatifiedHandwriting
open Catalog
set_option autoImplicit false

def maximumRecovery (p : Person) (d f x : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (x=min d f)

theorem shortfall (d f x : Nat) (h : maximumRecovery «rabbi-yochanan-b-napacha» d f x) : (x<d ↔ f<d) ∧ d-x=d-f := by
  unfold maximumRecovery at *
  grind

theorem soldAssets (d f x s : Nat) (h : maximumRecovery «rabbi-yochanan-b-napacha» d f x) (k : f<d) (l : d≤f+s) : x<d ∧ d-x≤s := by
  unfold maximumRecovery at *
  grind

end Talmud.RatifiedHandwriting
