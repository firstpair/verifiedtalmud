import VerifiedTalmud.Catalog

namespace Talmud.SurroundingParchment
open Catalog
set_option autoImplicit false

def letters (p : Person) (b n : Nat) (v : Prop) := p=«rav» ∧ (b≤4 ∧ n≤4 ∧ (v ↔ b=4 ∧ n=4))

theorem complete (b n : Nat) (x : letters «rav» b n True) : b+n=8 ∧ b=n := by
  unfold letters at *
  grind

theorem repair (b n : Nat) (x : letters «rav» b n False) : (letters «rav» 4 n True ∨ letters «rav» b 4 True ↔ b=4 ∨ n=4) ∧ ¬(letters «rav» 4 n True ∧ letters «rav» b 4 True) := by
  unfold letters at *
  grind

end Talmud.SurroundingParchment
