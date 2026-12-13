import VerifiedTalmud.Catalog

namespace Talmud.SignatureRemedy
open Catalog
set_option autoImplicit false

def collect (p : Person) (e l : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (e ∨ ¬l)

theorem distinction (l : Prop) : (collect «rabbi-yehoshua-b-levi» True l ∧ ¬ collect «rabbi-yehoshua-b-levi» False l) ↔ l := by
  unfold collect at *
  grind

theorem infer (e l : Prop) (x : ¬ collect «rabbi-yehoshua-b-levi» e l) : ¬e ∧ l ∧ collect «rabbi-yehoshua-b-levi» e (¬l) ∧ collect «rabbi-yehoshua-b-levi» (¬e) l := by
  unfold collect at *
  grind

end Talmud.SignatureRemedy
