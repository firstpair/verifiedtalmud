import VerifiedTalmud.Catalog

namespace Talmud.AnointingClaim
open Catalog
set_option autoImplicit false

def authority (p : Person) (a s k : Prop) := p=«abigail» ∧ ((k → a) ∧ (s → ¬k))

theorem challenge (a s k : Prop) (x : authority «abigail» a s k) (h : s) : ¬k ∧ authority «abigail» True s False := by
  unfold authority at *
  grind

theorem limit (a s : Prop) : (authority «abigail» a s True ∧ authority «abigail» a s False) ↔ a ∧ ¬s := by
  unfold authority at *
  grind

end Talmud.AnointingClaim
