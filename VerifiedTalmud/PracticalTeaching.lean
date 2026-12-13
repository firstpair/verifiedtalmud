import VerifiedTalmud.Catalog

namespace Talmud.PracticalTeaching
open Catalog
set_option autoImplicit false

def grounds (p : Person) (h l : Prop) := p=«rav-huna» ∧ (h ∨ l)

theorem reply (h l : Prop) : (grounds «rav-huna» h l ∧ ¬h) ↔ ¬h ∧ l := by
  unfold grounds at *
  grind

theorem stronger (h l : Prop) (x : grounds «rav-huna» h l) (y : ¬grounds «rav-huna» h False) : l ∧ grounds «rav-huna» False l ∧ ¬h := by
  unfold grounds at *
  grind

end Talmud.PracticalTeaching
