import VerifiedTalmud.Catalog

namespace Talmud.CollectionLabels
open Catalog
set_option autoImplicit false

def distinguish (p : Person) (a b : Nat) (f : Nat → Nat) := p=«abaye» ∧ (f a≠f b)

theorem separate (a b : Nat) (f : Nat → Nat) (x : distinguish «abaye» a b f) : a≠b ∧ distinguish «abaye» b a f := by
  unfold distinguish at *
  grind

theorem decode (a b k : Nat) (f : Nat → Nat) (x : distinguish «abaye» a b f) (h : k=a ∨ k=b) : (f k=f a ↔ k=a) ∧ (f k=f b ↔ k=b) := by
  unfold distinguish at *
  grind

end Talmud.CollectionLabels
