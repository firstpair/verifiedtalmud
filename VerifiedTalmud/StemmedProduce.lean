import VerifiedTalmud.Catalog

namespace Talmud.StemmedProduce
open Catalog
set_option autoImplicit false

def restricted (authority : Person) (fig pine stem attachment : Prop) :=
  authority = «rabbi-yochanan-b-napacha» ∧ ((fig ∧ stem) ∨ (pine ∧ attachment))

theorem stripped (f p : Prop) :
    ¬restricted «rabbi-yochanan-b-napacha» f p False False ∧
    (restricted «rabbi-yochanan-b-napacha» f p True True ↔ f ∨ p) := by
  simp [restricted]

theorem pivotal (f p a : Prop) :
    restricted «rabbi-yochanan-b-napacha» f p True a ∧ ¬restricted «rabbi-yochanan-b-napacha» f p False a ↔
    f ∧ ¬(p ∧ a) := by
  unfold restricted
  grind

end Talmud.StemmedProduce
