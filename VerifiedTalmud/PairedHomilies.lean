import VerifiedTalmud.Catalog

namespace Talmud.PairedHomilies
open Catalog
set_option autoImplicit false

def description (p : Person) (h w l : Prop) := p=«rabbi-elazar-b-pedat» ∧ ((¬w → ¬h) ∧ (¬l → ¬h))

theorem necessary (h w l : Prop) (x : description «rabbi-elazar-b-pedat» h w l) (k : h) : w ∧ l := by
  unfold description at *
  grind

theorem converse (w l : Prop) : (description «rabbi-elazar-b-pedat» True w l ∧ description «rabbi-elazar-b-pedat» False w l) ↔ w ∧ l := by
  unfold description at *
  grind

end Talmud.PairedHomilies
