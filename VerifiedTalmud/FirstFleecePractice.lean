import VerifiedTalmud.Catalog

namespace Talmud.FirstFleecePractice
open Catalog
set_option autoImplicit false

def fleece (p : Person) (l g : Prop) := p=«rav-nahman-b-yitzhak» ∧ (l ∧ g)

theorem outside (l g : Prop) : (g ∧ ¬fleece «rav-nahman-b-yitzhak» l g) ↔ g ∧ ¬l := by
  unfold fleece at *
  grind

theorem pair (l m g : Prop) (x : fleece «rav-nahman-b-yitzhak» l g) (y : ¬fleece «rav-nahman-b-yitzhak» m g) : l ∧ ¬m ∧ g := by
  unfold fleece at *
  grind

end Talmud.FirstFleecePractice
