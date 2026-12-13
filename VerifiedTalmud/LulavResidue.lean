import VerifiedTalmud.Catalog

namespace Talmud.LulavResidue
open Catalog
set_option autoImplicit false

def risk (p : Person) (i c : Prop) := p=«rabbah-b-nachmani» ∧ (i ∨ c)

theorem difference (i c : Prop) : (risk «rabbah-b-nachmani» i c ∧ ¬risk «rava» i c) ↔ i ∨ c := by
  have distinct : «rabbah-b-nachmani» ≠ «rava» := by decide
  unfold risk at *
  grind

theorem residual (i c : Prop) (a : risk «rabbah-b-nachmani» i c) : ¬risk «rabbah-b-nachmani» False c ↔ i ∧ ¬c := by
  unfold risk at *
  grind

end Talmud.LulavResidue
