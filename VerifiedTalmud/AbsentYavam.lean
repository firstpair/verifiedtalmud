import VerifiedTalmud.Catalog

namespace Talmud.AbsentYavam
open Catalog
set_option autoImplicit false

def risk (p : Person) (c e a b : Prop) := p=«shmuel-(amora)» ∧ ((a → c) ∧ (b → e))

theorem distinguish (c e a b : Prop) (x : risk «shmuel-(amora)» c e a b) (h : ¬c ∧ ¬e) : ¬a ∧ ¬b := by
  unfold risk at *
  grind

theorem both (c e : Prop) : (risk «shmuel-(amora)» c e True False ∨ risk «shmuel-(amora)» c e False True) ↔ c ∨ e := by
  unfold risk at *
  grind

end Talmud.AbsentYavam
