import VerifiedTalmud.Catalog

namespace Talmud.FirstFruitDispute
open Catalog
set_option autoImplicit false

def relief (p : Person) (f b : Prop) := p=«shimon-bar-yochai» ∧ f ∧ b

theorem first (f b : Prop) : f ∧ ¬relief «shimon-bar-yochai» f b ↔ f ∧ ¬b := by
  unfold relief at *
  grind

theorem common (f : Prop) : relief «shimon-bar-yochai» f True ∧ ¬relief «shimon-bar-yochai» f False ↔ f := by
  unfold relief at *
  grind

end Talmud.FirstFruitDispute
