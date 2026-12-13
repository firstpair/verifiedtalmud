import VerifiedTalmud.Catalog

namespace Talmud.ExplainedView
open Catalog
set_option autoImplicit false

def account (p : Person) (e a : Prop) := (p=«rabbah-b-nachmani» ∨ p=«rav-nachman-b-yaakov») ∧ e ∧ ¬a

theorem counter (e a : Prop) (h : account «rabbah-b-nachmani» e a) : account «rav-nachman-b-yaakov» e a ∧ ¬(e → a) := by
  have distinct : «rabbah-b-nachmani» ≠ «rav-nachman-b-yaakov» := by decide
  unfold account at *
  grind

theorem scope (e a : Prop) (x : account «rav-nachman-b-yaakov» e a) (c : Prop) : ((e ∧ c → a) ↔ ¬c) := by
  have distinct : «rabbah-b-nachmani» ≠ «rav-nachman-b-yaakov» := by decide
  unfold account at *
  grind

end Talmud.ExplainedView
