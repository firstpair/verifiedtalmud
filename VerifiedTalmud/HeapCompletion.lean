import VerifiedTalmud.Catalog

namespace Talmud.HeapCompletion
open Catalog
set_option autoImplicit false

def pile (p : Person) (i s a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((a ↔ ¬i ∨ s))

theorem dispute (i s : Prop) : (pile «rabbi-yochanan-b-napacha» i s False ∧ pile «rabbi-yochanan-b-napacha» False s True) ↔ i ∧ ¬s := by
  unfold pile at *
  grind

theorem intention (s a : Prop) : (pile «rabbi-yochanan-b-napacha» True s a ∧ pile «rabbi-yochanan-b-napacha» False s a) ↔ s ∧ a := by
  unfold pile at *
  grind

end Talmud.HeapCompletion
