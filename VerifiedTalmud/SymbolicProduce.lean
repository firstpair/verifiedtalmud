import VerifiedTalmud.Catalog

namespace Talmud.SymbolicProduce
open Catalog
set_option autoImplicit false

def exchange (p : Person) (v f : Prop) := (p=«rav-nachman-b-yaakov» ∧ v) ∨ (p=«rav-sheshet» ∧ (v ∨ f))

theorem difference (v f : Prop) : (exchange «rav-sheshet» v f ∧ ¬exchange «rav-nachman-b-yaakov» v f) ↔ f ∧ ¬v := by
  have distinct : «rav-nachman-b-yaakov» ≠ «rav-sheshet» := by decide
  unfold exchange at *
  grind

theorem both (v f : Prop) : (¬exchange «rav-sheshet» v f ∧ ¬exchange «rav-nachman-b-yaakov» v f) ↔ ¬v ∧ ¬f := by
  have distinct : «rav-nachman-b-yaakov» ≠ «rav-sheshet» := by decide
  unfold exchange at *
  grind

end Talmud.SymbolicProduce
