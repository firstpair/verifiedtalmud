import VerifiedTalmud.Catalog

namespace Talmud.HighCanopy
open Catalog
set_option autoImplicit false

def clear (p : Person) (h : Nat) (r : Prop) := p=«rav» ∧ (h≤20 ∨ r)

theorem room (h : Nat) : (clear «rav» h True ∧ ¬ clear «rav» h False) ↔ 20<h := by
  unfold clear at *
  grind

theorem limit (h k : Nat) (r : Prop) (x : clear «rav» h r) : ¬ clear «rav» (h+k) r ↔ ¬r ∧ 20-h<k := by
  unfold clear at *
  grind

end Talmud.HighCanopy
