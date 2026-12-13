import VerifiedTalmud.Catalog

namespace Talmud.EqualCapital
open Catalog
set_option autoImplicit false

def meals (p : Person) (b a : Nat) := p=«rava» ∧ (a<b)

theorem rank (b a k : Nat) (x : meals «rava» b a) : meals «rava» (b+k) (a+k) ∧ b-a≥1 := by
  unfold meals at *
  grind

theorem reverse (b a k : Nat) (x : meals «rava» b a) : (meals «rava» b (a+k) ↔ k<b-a) ∧ (b=a+k ↔ k=b-a) := by
  unfold meals at *
  grind

end Talmud.EqualCapital
