import VerifiedTalmud.Catalog

namespace Talmud.DiscardedLimb
open Catalog
set_option autoImplicit false

def concern (p : Person) (w l v : Prop) := p=«rav-nachman-b-yaakov» ∧ (w ∧ l ∧ v)

theorem limit (w l : Prop) : (concern «rav-nachman-b-yaakov» w l True ∧ ¬ concern «rav-nachman-b-yaakov» w l False) ↔ w ∧ l := by
  unfold concern at *
  grind

theorem broad (w l v : Prop) : ((w ∧ l) ∧ ¬concern «rav-nachman-b-yaakov» w l v) ↔ w ∧ l ∧ ¬v := by
  unfold concern at *
  grind

end Talmud.DiscardedLimb
