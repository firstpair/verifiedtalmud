import VerifiedTalmud.Catalog

namespace Talmud.HavdalaFallback
open Catalog
set_option autoImplicit false

def remedy (p : Person) (r h a : Prop) := p=«rava» ∧ (r ∨ (h ∧ ¬a))

theorem difference (r h c a : Prop) : (remedy «rava» r h a ∧ ¬ remedy «rava» r h c) ↔ ¬r ∧ h ∧ c ∧ ¬a := by
  unfold remedy at *
  grind

theorem independent (c a : Prop) : (remedy «rava» False True c ↔ remedy «rava» False True a) ↔ (c ↔ a) := by
  unfold remedy at *
  grind

end Talmud.HavdalaFallback
