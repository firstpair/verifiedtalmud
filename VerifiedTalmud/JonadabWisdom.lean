import VerifiedTalmud.Catalog

namespace Talmud.JonadabWisdom
open Catalog
set_option autoImplicit false

def interpret (p : Person) (w v g : Prop) := p=«rav» ∧ (w ∧ v ∧ (v → ¬g))

theorem counter (w v g : Prop) (x : interpret «rav» w v g) : ¬g ∧ ¬(w → g) := by
  unfold interpret at *
  grind

theorem scope (w v g : Prop) (x : interpret «rav» w v g) (a : Prop) (h : w ∧ a → g) : ¬a ∧ ¬(w → a) := by
  unfold interpret at *
  grind

end Talmud.JonadabWisdom
