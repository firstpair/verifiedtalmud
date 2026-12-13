import VerifiedTalmud.Catalog

namespace Talmud.ExpectedContents
open Catalog
set_option autoImplicit false

def content (p : Person) (l w : Prop) := p=«rava» ∧ (w ↔ ¬l)

theorem distinct (l m : Prop) (x : content «rava» l True) (y : content «rava» m False) : ¬l ∧ m ∧ ¬(l ↔ m) := by
  unfold content at *
  grind

theorem switch (l w : Prop) (a : content «rava» l w) : content «rava» (¬l) (¬w) ∧ ¬content «rava» (¬l) w := by
  unfold content at *
  grind

end Talmud.ExpectedContents
