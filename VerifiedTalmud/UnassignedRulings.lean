import VerifiedTalmud.Catalog

namespace Talmud.UnassignedRulings
open Catalog
set_option autoImplicit false

def finish (p : Person) (q : Person) (k a b : Prop) := p=«rav-nachman-b-yaakov» ∧ q=«rav-sheshet» ∧ ((k ∧ a ∧ b) ∨ (¬k ∧ (a ↔ ¬b)))

theorem identify (k a b : Prop) (x : finish «rav-nachman-b-yaakov» «rav-sheshet» k a b) : ((a ↔ b) ↔ k) ∧ (a ∨ b) := by
  unfold finish at *
  grind

theorem symmetry (k a b : Prop) (x : finish «rav-nachman-b-yaakov» «rav-sheshet» k a b) : finish «rav-nachman-b-yaakov» «rav-sheshet» k b a ∧ (¬k → ¬ finish «rav-nachman-b-yaakov» «rav-sheshet» k a a) := by
  unfold finish at *
  grind

end Talmud.UnassignedRulings
