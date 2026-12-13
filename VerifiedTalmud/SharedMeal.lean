import VerifiedTalmud.Catalog

namespace Talmud.SharedMeal
open Catalog
set_option autoImplicit false

def residue (p : Person) (h w : Prop) := p=«rabbi-elazar-b-shimon» ∧ h ∧ w

theorem split (h w : Prop) : residue «rabbi-elazar-b-shimon» h w ↔ ¬(¬h ∨ ¬w) := by
  unfold residue at *
  grind

theorem remove (h w : Prop) (h1 : residue «rabbi-elazar-b-shimon» h w) : w ∧ ¬residue «rabbi-elazar-b-shimon» False w ∧ ¬residue «rabbi-elazar-b-shimon» h False := by
  unfold residue at *
  grind

end Talmud.SharedMeal
