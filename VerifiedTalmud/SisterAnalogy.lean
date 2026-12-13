import VerifiedTalmud.Catalog

namespace Talmud.SisterAnalogy
open Catalog
set_option autoImplicit false

def extension (p : Person) (r s : Prop) := p=«rabbi-ila-jerusalem» ∧ (r → s)

theorem transfer (r s : Prop) (x : extension «rabbi-ila-jerusalem» r s) (y : r) : s ∧ ¬ extension «rabbi-ila-jerusalem» r (¬s) := by
  unfold extension at *
  grind

theorem converse (r : Prop) : (extension «rabbi-ila-jerusalem» r True ∧ ¬ extension «rabbi-ila-jerusalem» True r) ↔ ¬r := by
  unfold extension at *
  grind

end Talmud.SisterAnalogy
