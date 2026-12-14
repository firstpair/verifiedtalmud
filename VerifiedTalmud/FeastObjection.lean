import VerifiedTalmud.Catalog

namespace Talmud.FeastObjection
open Catalog
set_option autoImplicit false

def answer (p : Person) (o g w : Prop) := p=«rabbi-yosei-b-zimra» ∧ (¬o ∧ g ∧ (g → w))

theorem distinction (o g w : Prop) (h : answer «rabbi-yosei-b-zimra» o g w) : w ∧ ¬(¬o → ¬w) := by
  unfold answer at *
  grind

theorem conflict (o g w : Prop) (h : answer «rabbi-yosei-b-zimra» o g w) (a : Prop) (k : a → (w → o)) : ¬a ∧ ¬o := by
  unfold answer at *
  grind

end Talmud.FeastObjection
