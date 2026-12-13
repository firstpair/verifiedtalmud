import VerifiedTalmud.Catalog

namespace Talmud.BloodProceeds
open Catalog
set_option autoImplicit false

def sales (p : Person) (f : Prop → Prop → Prop → Prop) (a b : Prop) := p=«rabbi-elazar-b-pedat» ∧ ¬f False False a ∧ f False False b

theorem impossible (f : Prop → Prop → Prop → Prop) (a : Prop) : ¬sales «rabbi-elazar-b-pedat» f a a := by
  unfold sales at *
  grind

theorem extra (f : Prop → Prop → Prop → Prop) (a b : Prop) (h : sales «rabbi-elazar-b-pedat» f a b) : a ↔ ¬b := by
  unfold sales at h
  by_cases a <;> by_cases b <;> simp_all

end Talmud.BloodProceeds
