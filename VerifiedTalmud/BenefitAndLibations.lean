import VerifiedTalmud.Catalog

namespace Talmud.BenefitAndLibations
open Catalog
set_option autoImplicit false

def distinguish (p : Person) (b m s a : Prop) := p=«shimon-bar-yochai» ∧ (¬b ∧ ¬m ∧ ¬s ∧ a)

theorem equivalence (b m s a : Prop) (h : distinguish «shimon-bar-yochai» b m s a) : ¬(¬b → m) ∧ ¬(¬s → ¬a) := by
  unfold distinguish at *
  grind

theorem collapse (b m s a : Prop) (h : distinguish «shimon-bar-yochai» b m s a) (v : Prop) (k : v → (b ↔ ¬m) ∨ (s ↔ a)) : ¬v := by
  unfold distinguish at *
  grind

end Talmud.BenefitAndLibations
