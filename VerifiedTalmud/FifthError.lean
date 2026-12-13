import VerifiedTalmud.Catalog

namespace Talmud.FifthError
open Catalog
set_option autoImplicit false

def fifth (p : Person) (n m l : Prop) := p=«abaye» ∧ ((l → n) ∧ (m → ¬n))

theorem caseSplit (n m l : Prop) (x : fifth «abaye» n m l) : (m → ¬l) ∧ (l → ¬m) := by
  unfold fifth at *
  grind

theorem insufficient (n m : Prop) : (fifth «abaye» n m True ∧ fifth «abaye» n m False) ↔ n ∧ ¬m := by
  unfold fifth at *
  grind

end Talmud.FifthError
