import VerifiedTalmud.Catalog

namespace Talmud.ParentGarment
open Catalog
set_option autoImplicit false

def parent (p : Person) (f m l : Prop) := p=«rebbi-eudaimon-b-tanhum» ∧ (((f ∨ m) ↔ l))

theorem either (f m : Prop) : parent «rebbi-eudaimon-b-tanhum» f m True ↔ f ∨ m := by
  unfold parent at *
  grind

theorem both (f m l : Prop) (x : parent «rebbi-eudaimon-b-tanhum» f m l) : parent «rebbi-eudaimon-b-tanhum» m f l ∧ (¬l → ¬f ∧ ¬m) := by
  unfold parent at *
  grind

end Talmud.ParentGarment
