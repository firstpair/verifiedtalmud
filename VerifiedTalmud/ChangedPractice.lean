import VerifiedTalmud.Catalog

namespace Talmud.ChangedPractice
open Catalog
set_option autoImplicit false

def reply (p : Person) (a b c : Prop) := p=«rabbi-abahu» ∧ ((¬c → (a ↔ b)))

theorem change (a b c : Prop) (h : reply «rabbi-abahu» a b c) (x : a) (y : ¬b) : c := by
  unfold reply at *
  grind

theorem underdetermined : reply «rabbi-abahu» True False True ∧ reply «rabbi-abahu» True True True := by
  unfold reply at *
  grind

end Talmud.ChangedPractice
