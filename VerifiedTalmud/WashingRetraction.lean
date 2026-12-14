import VerifiedTalmud.Catalog

namespace Talmud.WashingRetraction
open Catalog
set_option autoImplicit false

def report (p : Person) (t v : Prop) := p=«rava» ∧ (v ↔ ¬t)

theorem order (t u v w : Prop) (x : report «rava» t v) (y : report «rava» u w) (h : v ∧ ¬w) : ¬t ∧ u ∧ ¬(t ↔ u) := by
  unfold report at *
  grind

theorem agreement (t v : Prop) (x : report «rava» t v) : ((v ↔ False) ↔ t) ∧ ¬(report «rava» (¬t) v) := by
  unfold report at *
  grind

end Talmud.WashingRetraction
