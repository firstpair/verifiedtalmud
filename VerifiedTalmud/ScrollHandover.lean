import VerifiedTalmud.Catalog

namespace Talmud.ScrollHandover
open Catalog
set_option autoImplicit false

def practice (p : Person) (t a : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (t ∧ ¬a)

theorem distinction (t a : Prop) (x : practice «rabbi-yochanan-b-napacha» t a) : ¬(t → a) ∧ ¬practice «rabbi-yochanan-b-napacha» a t := by
  unfold practice at *
  grind

theorem policy (b : Prop) : ¬practice «rabbi-yochanan-b-napacha» b b := by
  unfold practice at *
  grind

end Talmud.ScrollHandover
