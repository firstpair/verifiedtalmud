import VerifiedTalmud.Catalog

namespace Talmud.DischargedLien
open Catalog
set_option autoImplicit false

def document (speaker : Person) (p r l : Prop) := speaker=«rabbi-yochanan-b-napacha» ∧ ((r → l) ∧ (p → ¬l))

theorem spent (p r l : Prop) (x : document «rabbi-yochanan-b-napacha» p r l) (y : p) : ¬r ∧ ¬l := by
  unfold document at *
  grind

theorem other : document «rabbi-yochanan-b-napacha» False False True ∧ document «rabbi-yochanan-b-napacha» False True True := by
  unfold document at *
  grind

end Talmud.DischargedLien
