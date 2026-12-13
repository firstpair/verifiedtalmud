import VerifiedTalmud.Catalog

namespace Talmud.ProduceDeadline
open Catalog
set_option autoImplicit false

def deadline (p : Person) (m t : Nat) (r : Prop) := p=«rabbi-akiva» ∧ (r → m≤t)

theorem late (m t : Nat) (r : Prop) (k : deadline «rabbi-akiva» m t r) (h : t<m) : ¬r ∧ ¬deadline «rabbi-akiva» m t True := by
  unfold deadline at *
  grind

theorem advance (m t k : Nat) (h : t<m) : (deadline «rabbi-akiva» (m-k) t True ↔ m-t≤k) ∧ m-t>0 := by
  unfold deadline at *
  grind

end Talmud.ProduceDeadline
