import VerifiedTalmud.Catalog

namespace Talmud.SeedRevision
open Catalog
set_option autoImplicit false

def food (p : Person) (a b : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (a ∨ b)

theorem switch (a b : Prop) : (food «rabbi-yochanan-b-napacha» a b ∧ ¬a) ↔ ¬a ∧ b := by
  unfold food at *
  grind

theorem asymmetry (a b : Prop) : (food «rabbi-yochanan-b-napacha» a b ∧ food «rabbi-yochanan-b-napacha» a (¬b)) ↔ a := by
  unfold food at *
  grind

end Talmud.SeedRevision
