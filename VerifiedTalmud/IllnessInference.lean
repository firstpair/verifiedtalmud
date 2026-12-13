import VerifiedTalmud.Catalog

namespace Talmud.IllnessInference
open Catalog
set_option autoImplicit false

def account (p : Person) (f l s : Prop) := (p=«abaye» ∧ (s ∨ f)) ∨ (p=«rava» ∧ (s ∨ l))

theorem challenge (f l : Prop) (x : account «abaye» f l False) (y : account «rava» f l False) : ¬(∀ s : Prop, account «abaye» f l s ∧ account «rava» f l s → s) ∧ (f ∧ l) := by
  have distinct : «abaye» ≠ «rava» := by decide
  refine ⟨fun h => h False ⟨x,y⟩, ?_⟩
  unfold account at *
  grind

theorem minimal (f l : Prop) : ((∀ s : Prop, account «abaye» f l s ∧ account «rava» f l s → s) ↔ ¬(f ∧ l)) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold account
  constructor
  · intro h
    have z := h False
    grind
  · intro h s
    grind

end Talmud.IllnessInference
