import VerifiedTalmud.Catalog

namespace Talmud.ConsecratedDebt
open Catalog
set_option autoImplicit false

def objection (p : Person) (c t g : Prop) := p=«rav-nachman-b-yaakov» ∧ (¬c ∧ (g ↔ t))

theorem counter (c t g : Prop) (x : objection «rav-nachman-b-yaakov» c t g) : ((¬c → g) ↔ t) ∧ (¬g → ¬c ∧ ¬t) := by
  unfold objection at *
  grind

theorem contrast (c t g : Prop) (x : objection «rav-nachman-b-yaakov» c t g) : objection «rav-nachman-b-yaakov» c (¬t) (¬g) ∧ ¬objection «rav-nachman-b-yaakov» c (¬t) g := by
  unfold objection at *
  grind

end Talmud.ConsecratedDebt
