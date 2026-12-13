import VerifiedTalmud.Catalog

namespace Talmud.SabbathFine
open Catalog
set_option autoImplicit false

def cooking (p : Person) (i d m : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ((m ↔ i ∧ d))

theorem timing (i d m : Prop) (x : cooking «rabbi-yehudah-b-ilai» i d m) : (i ∧ ¬m ↔ i ∧ ¬d) ∧ (m → i) := by
  unfold cooking at *
  grind

theorem change (i d m : Prop) (x : cooking «rabbi-yehudah-b-ilai» i d m) : (cooking «rabbi-yehudah-b-ilai» i (¬d) m ↔ ¬i) := by
  unfold cooking at *
  grind

end Talmud.SabbathFine
