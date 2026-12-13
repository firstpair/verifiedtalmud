import VerifiedTalmud.Catalog

namespace Talmud.DeferredPaschal
open Catalog
set_option autoImplicit false

def purpose (p : Person) (s i v : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((s → ¬i ∧ ¬v) ∧ (¬s → i ∧ v))

theorem paired (s i v : Prop) (x : purpose «rabbi-yochanan-b-napacha» s i v) : (i ↔ v) ∧ (s ↔ ¬i) := by
  unfold purpose at *
  grind

theorem excluded (i v : Prop) : ¬purpose «rabbi-yochanan-b-napacha» True i v ∧ ¬purpose «rabbi-yochanan-b-napacha» False i v ↔ ¬(i ↔ v) := by
  unfold purpose at *
  grind

end Talmud.DeferredPaschal
