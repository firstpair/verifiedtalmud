import VerifiedTalmud.Catalog

namespace Talmud.PredatorScale
open Catalog
set_option autoImplicit false

def size (p : Person) (l : Prop) (w r a : Nat) := p=«rabbi-yehudah-b-ilai» ∧ ((l ∧ r≤a) ∨ (¬l ∧ w≤a))

theorem distinction (w r a : Nat) : (size «rabbi-yehudah-b-ilai» False w r a ∧ ¬ size «rabbi-yehudah-b-ilai» True w r a) ↔ w≤a ∧ a<r := by
  unfold size at *
  grind

theorem uniform (w r : Nat) (h : w≤r) : (size «rabbi-yehudah-b-ilai» True w r w ↔ size «rabbi-yehudah-b-ilai» False w r w) ↔ w=r := by
  unfold size at *
  grind

end Talmud.PredatorScale
