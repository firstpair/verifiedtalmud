import VerifiedTalmud.Catalog

namespace Talmud.FloatingBoatOmen
open Catalog
set_option autoImplicit false

def prediction (h l p f : Prop) := ((p ↔ h) ∧ (f ↔ h ∧ l))

theorem family (h l p f : Prop) (x : prediction h l p f) : (f → p) ∧ (p ∧ ¬f ↔ h ∧ ¬l) := by
  unfold prediction at *
  grind

theorem noSign (h l p f : Prop) (x : prediction h l p f) : (¬p ∧ ¬f ↔ ¬h) := by
  unfold prediction at *
  grind

end Talmud.FloatingBoatOmen
