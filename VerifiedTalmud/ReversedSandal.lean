import VerifiedTalmud.Catalog

namespace Talmud.ReversedSandal
open Catalog
set_option autoImplicit false

def appearsOut (p : Person) (o r : Prop) := p=«shmuel-(amora)» ∧ ((o ∧ ¬r) ∨ (¬o ∧ r))

theorem misleading (o r : Prop) (x : appearsOut «shmuel-(amora)» o r) : (¬o ↔ r) ∧ ¬(o ↔ r) := by
  unfold appearsOut at *
  grind

theorem ambiguity (o r : Prop) : appearsOut «shmuel-(amora)» o r ↔ appearsOut «shmuel-(amora)» (¬o) (¬r) := by
  unfold appearsOut at *
  grind

end Talmud.ReversedSandal
