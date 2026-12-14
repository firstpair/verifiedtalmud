import VerifiedTalmud.Catalog

namespace Talmud.SecondDocumentWitness
open Catalog
set_option autoImplicit false

def reading (p : Person) (w r s : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((r → w) ∧ (s → w) ∧ (w → (r ↔ ¬s)))

theorem dispute (w r s : Prop) (x : reading «rabbi-yochanan-b-napacha» w r s) : (w ↔ r ∨ s) ∧ ¬(r ∧ s) := by
  unfold reading at *
  grind

theorem underlying (w r s : Prop) (x : reading «rabbi-yochanan-b-napacha» w r s) (y : w) : ¬(¬r ∧ ¬s) ∧ (r ↔ ¬s) := by
  unfold reading at *
  grind

end Talmud.SecondDocumentWitness
