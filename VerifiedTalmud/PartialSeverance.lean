import VerifiedTalmud.Catalog

namespace Talmud.PartialSeverance
open Catalog
set_option autoImplicit false

def risk (p : Person) (a b m : Prop) := p=«rabbi-akiva» ∧ (a ∧ b ∧ m)

theorem retroactive (a b m : Prop) : (risk «rabbi-akiva» a b m ∧ ¬ risk «rabbi-akiva» a b False) ↔ a ∧ b ∧ m := by
  unfold risk at *
  grind

theorem order (a b m : Prop) (h : m → b) (k : b → a) : risk «rabbi-akiva» a b m ↔ m := by
  unfold risk at *
  grind

end Talmud.PartialSeverance
