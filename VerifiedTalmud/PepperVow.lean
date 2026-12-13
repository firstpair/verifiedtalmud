import VerifiedTalmud.Catalog

namespace Talmud.PepperVow
open Catalog
set_option autoImplicit false

def vow (p : Person) (o i a : Prop) := p=«shmuel-(amora)» ∧ ((o ↔ ¬i) ∧ (a ↔ ¬o))

theorem direction (o i a : Prop) (h : vow «shmuel-(amora)» o i a) : (a ↔ i) ∧ ¬(o ∧ a) := by
  unfold vow at *
  grind

theorem reversal (o i a : Prop) (h : vow «shmuel-(amora)» o i a) : vow «shmuel-(amora)» i o (¬a) ∧ ¬vow «shmuel-(amora)» i o a := by
  unfold vow at *
  grind

end Talmud.PepperVow
