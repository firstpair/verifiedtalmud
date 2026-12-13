import VerifiedTalmud.Catalog

namespace Talmud.InternalWeakening
open Catalog
set_option autoImplicit false

def rely (p : Person) (i w : Prop) := p=«shammai» ∧ i ∨ p=«hillel» ∧ i ∧ ¬w

theorem gap (i w : Prop) : (rely «shammai» i w ∧ ¬rely «hillel» i w) ↔ i ∧ w := by
  have distinct : «shammai» ≠ «hillel» := by decide
  unfold rely at *
  grind

theorem weak (i w : Prop) (h : rely «hillel» i w) : rely «shammai» i w ∧ rely «hillel» i False ∧ ¬w := by
  have distinct : «shammai» ≠ «hillel» := by decide
  unfold rely at *
  grind

end Talmud.InternalWeakening
