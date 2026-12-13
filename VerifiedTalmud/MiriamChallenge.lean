import VerifiedTalmud.Catalog

namespace Talmud.MiriamChallenge
open Catalog
set_option autoImplicit false

def scope (p : Person) (b g a : Nat) := p=«miriam» ∧ (a=b+g)

theorem greater (b g a : Nat) (h : scope «miriam» b g a) : (b<a ↔ 0<g) ∧ a-b=g := by
  unfold scope at *
  grind

theorem uncertainty (b g a k : Nat) (h : scope «miriam» b g a) (x : k≤b) : a-k=g+(b-k) ∧ g≤a-k := by
  unfold scope at *
  grind

end Talmud.MiriamChallenge
