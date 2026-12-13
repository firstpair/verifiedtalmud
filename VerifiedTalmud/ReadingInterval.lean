import VerifiedTalmud.Catalog

namespace Talmud.ReadingInterval
open Catalog
set_option autoImplicit false

def skip (p : Person) (o t : Prop) (s m : Nat) := p=«abaye» ∧ (¬t ∨ o) ∧ s<m

theorem contrast (o : Prop) (s m : Nat) : skip «abaye» o False s m ∧ ¬skip «abaye» o True s m ↔ ¬o ∧ s<m := by
  unfold skip at *
  grind

theorem delay (o t : Prop) (s m k : Nat) (h : skip «abaye» o t s m) : skip «abaye» o t (s+k) m ↔ k<m-s := by
  unfold skip at *
  grind

end Talmud.ReadingInterval
