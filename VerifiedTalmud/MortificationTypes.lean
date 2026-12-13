import VerifiedTalmud.Catalog

namespace Talmud.MortificationTypes
open Catalog
set_option autoImplicit false

def annulment (p : Person) (m a y r : Prop) := p=«rabbi-yose-b-chalafta» ∧ (y ∧ (r ↔ m ∨ a))

theorem difference (m a y r : Prop) (x : annulment «rabbi-yose-b-chalafta» m a y r) : (y ∧ ¬r ↔ ¬m ∧ ¬a) ∧ (r → y) := by
  unfold annulment at *
  grind

theorem separation (m a y r : Prop) (x : annulment «rabbi-yose-b-chalafta» m a y r) : (annulment «rabbi-yose-b-chalafta» m (¬a) y r ↔ m) := by
  unfold annulment at *
  grind

end Talmud.MortificationTypes
