import VerifiedTalmud.Catalog

namespace Talmud.BasketDisgust
open Catalog
set_option autoImplicit false

def answer (p : Person) (r s m : Prop) := p=«rebbi-abun-b-rebbi-hiyya» ∧ ((r → m) ∧ (s → ¬m))

theorem objection (r s m : Prop) (x : answer «rebbi-abun-b-rebbi-hiyya» r s m) (h : s) : ¬r ∧ ¬m := by
  unfold answer at *
  grind

theorem consistency (r s : Prop) : (answer «rebbi-abun-b-rebbi-hiyya» r s True ∨ answer «rebbi-abun-b-rebbi-hiyya» r s False) ↔ ¬(r ∧ s) := by
  unfold answer at *
  grind

end Talmud.BasketDisgust
