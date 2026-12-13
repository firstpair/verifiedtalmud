import VerifiedTalmud.Catalog

namespace Talmud.PaternalBenefit
open Catalog
set_option autoImplicit false

def support (p : Person) (f s d : Prop) := p=«rabbi-yonatan» ∧ ((d → f) ∧ (s → ¬f))

theorem direction (f s d : Prop) (h : support «rabbi-yonatan» f s d) : (d → ¬s) ∧ (s → ¬d) := by
  unfold support at *
  grind

theorem inverse (s : Prop) : (support «rabbi-yonatan» True s True ↔ ¬s) ∧ support «rabbi-yonatan» True False True := by
  unfold support at *
  grind

end Talmud.PaternalBenefit
