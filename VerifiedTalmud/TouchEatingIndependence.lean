import VerifiedTalmud.Catalog

namespace Talmud.TouchEatingIndependence
open Catalog
set_option autoImplicit false

def rule (p : Person) (e t : Prop) := (p=«ulla» ∧ ¬e) ∨ (p=«rabbi-yonatan» ∧ t)

theorem joint (e t : Prop) : (rule «ulla» e t ∧ rule «rabbi-yonatan» e t) ↔ ¬e ∧ t := by
  have distinct : «ulla» ≠ «rabbi-yonatan» := by decide
  unfold rule at *
  grind

theorem independence : (rule «ulla» False False ∧ ¬rule «rabbi-yonatan» False False) ∧ (rule «rabbi-yonatan» True True ∧ ¬rule «ulla» True True) := by
  have distinct : «ulla» ≠ «rabbi-yonatan» := by decide
  unfold rule at *
  grind

end Talmud.TouchEatingIndependence
