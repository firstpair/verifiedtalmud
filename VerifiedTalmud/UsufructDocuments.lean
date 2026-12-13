import VerifiedTalmud.Catalog

namespace Talmud.UsufructDocuments
open Catalog
set_option autoImplicit false

def parallel (p : Person) (b d : Prop) := p=«rav-zera» ∧ (b ↔ d)

theorem force (b d : Prop) (x : parallel «rav-zera» b d) : (¬b ↔ ¬d) ∧ ¬parallel «rav-zera» (¬b) d := by
  unfold parallel at *
  grind

theorem neutral (b d : Prop) (x : parallel «rav-zera» b d) : parallel «rav-zera» (¬b) (¬d) ∧ ¬parallel «rav-zera» d (¬b) := by
  unfold parallel at *
  grind

end Talmud.UsufructDocuments
