import VerifiedTalmud.Catalog

namespace Talmud.WineOnlyArgument
open Catalog
set_option autoImplicit false

def reason (p : Person) (w a : Prop) := p=«rabbi-elazar-hakappar» ∧ (w ∧ (w → a))

theorem extension (w a : Prop) (h : reason «rabbi-elazar-hakappar» w a) : a ∧ (¬a → ¬w) := by
  unfold reason at *
  grind

theorem limit : ¬(∀ w a : Prop, (w → a) → a → reason «rabbi-elazar-hakappar» w a) := by
 intro h
 have t := h False True (by simp) trivial
 simp [reason] at t

end Talmud.WineOnlyArgument
