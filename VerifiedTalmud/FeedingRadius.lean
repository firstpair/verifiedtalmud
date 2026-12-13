import VerifiedTalmud.Catalog

namespace Talmud.FeedingRadius
open Catalog
set_option autoImplicit false

def band (p : Person) (d f : Nat) := p=«abaye» ∧ 50<d ∧ d≤f

theorem nonempty (f : Nat) : (∃ d, band «abaye» d f) ↔ 50<f := by
  constructor
  · rintro ⟨d,_,x,y⟩
    omega
  · intro h
    exact ⟨f,rfl,h,by omega⟩

theorem span (d f : Nat) (x : band «abaye» d f) (n : Nat) : band «abaye» (d+n) f ↔ n≤f-d := by
  unfold band at *
  grind

end Talmud.FeedingRadius
