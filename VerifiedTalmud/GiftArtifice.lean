import VerifiedTalmud.Catalog

namespace Talmud.GiftArtifice
open Catalog
set_option autoImplicit false

def survives (p : Person) (f r : Nat) := p=«rava» ∧ 0<f ∧ 0<r

theorem order (t r : Nat) (a : r≤t) : survives «rava» (t-r) r ↔ 0<r ∧ r<t := by
  unfold survives at *
  grind

theorem second (f r : Nat) (a : survives «rava» f r) : ¬survives «rava» r 0 ∧ survives «rava» r f ∧ f+r>r := by
  unfold survives at *
  grind

end Talmud.GiftArtifice
