import VerifiedTalmud.Catalog

namespace Talmud.FishFeatures
open Catalog
set_option autoImplicit false

def fish (p : Person) (h s a : Prop) := p=«rav-huna» ∧ (a ↔ h ∧ s) ∨ p=«rav-nachman-b-yaakov» ∧ (a ↔ h ∨ s)

theorem disagreement (h s a b : Prop) (x : fish «rav-huna» h s a) (y : fish «rav-nachman-b-yaakov» h s b) : (¬a ∧ b ↔ (h ↔ ¬s)) ∧ (a → b) := by
  have distinct : «rav-huna» ≠ «rav-nachman-b-yaakov» := by decide
  unfold fish at *
  grind

theorem shared (h s : Prop) : (∃ a : Prop, fish «rav-huna» h s a ∧ fish «rav-nachman-b-yaakov» h s a) ↔ (h ↔ s) := by
  have d : «rav-huna» ≠ «rav-nachman-b-yaakov» := by decide
  unfold fish
  constructor
  · rintro ⟨a,x,y⟩
    grind
  · intro eq
    exact ⟨h,by grind⟩

end Talmud.FishFeatures
