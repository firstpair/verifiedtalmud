import VerifiedTalmud.Catalog

namespace Talmud.OwnerPresence
open Catalog
set_option autoImplicit false

def reading (p : Person) (b s : Prop) := p=«rava» ∧ (b ∨ s)

theorem overlap (b s : Prop) : (reading «rava» b s ∧ reading «rava» (¬b) (¬s)) ↔ (b ↔ ¬s) := by
  unfold reading at *
  grind

theorem borrow (b s : Prop) (h : reading «rava» b s) (x : Prop) (k : x ↔ b) : (¬x ↔ ¬b ∧ s) ∧ (¬s → x) := by
  unfold reading at *
  grind

end Talmud.OwnerPresence
