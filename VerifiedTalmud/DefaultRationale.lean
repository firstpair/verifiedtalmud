import VerifiedTalmud.Catalog

namespace Talmud.DefaultRationale
open Catalog
set_option autoImplicit false

def rationale (p : Person) (u a d : Prop) := p=«rabbi-yonatan» ∧ ((u → d) ∧ (a → d))

theorem independence : rationale «rabbi-yonatan» True False True ∧ ¬rationale «rabbi-yonatan» True False False := by
  unfold rationale at *
  grind

theorem limits (u a d : Prop) (x : rationale «rabbi-yonatan» u a d) (h : ¬d) : ¬u ∧ ¬a := by
  unfold rationale at *
  grind

end Talmud.DefaultRationale
