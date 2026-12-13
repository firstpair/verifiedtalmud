import VerifiedTalmud.Catalog

namespace Talmud.RelatedWidows
open Catalog
set_option autoImplicit false

def release (p : Person) (r s m : Prop) := p=«shimon-bar-yochai» ∧ (r ∧ ¬s ∧ ¬m)

theorem distinguish (r s m : Prop) (h : release «shimon-bar-yochai» r s m) : ¬(r ↔ s) ∧ ¬(r → m) := by
  unfold release at *
  grind

theorem stability (r s m a b c : Prop) (h : release «shimon-bar-yochai» r s m) (k : release «shimon-bar-yochai» a b c) : (r ↔ a) ∧ (s ↔ b) ∧ ¬(r ↔ b) := by
  unfold release at *
  grind

end Talmud.RelatedWidows
