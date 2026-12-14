import VerifiedTalmud.Catalog

namespace Talmud.HandsAndProduce
open Catalog
set_option autoImplicit false

def effects (p : Person) (f t o : Prop) := p=«rabbi-meir» ∧ (t ∧ (o ↔ f))

theorem diagnose (f t o : Prop) (h : effects «rabbi-meir» f t o) : (t ∧ ¬o ↔ ¬f) ∧ (o → t) := by
  unfold effects at *
  grind

theorem house (t o a b : Prop) (h : effects «rabbi-meir» True t o) (k : effects «rabbi-meir» False a b) : (t ↔ a) ∧ o ∧ ¬b := by
  unfold effects at *
  grind

end Talmud.HandsAndProduce
