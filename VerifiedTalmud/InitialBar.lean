import VerifiedTalmud.Catalog

namespace Talmud.InitialBar
open Catalog
set_option autoImplicit false

def durable (p : Person) (i t : Prop) := p=«rav» ∧ i ∧ t

theorem scope (i t : Prop) : i ∧ ¬durable «rav» i t ↔ i ∧ ¬t := by
  unfold durable at *
  grind

theorem contrast (i t : Prop) (h : durable «rav» i t) : i ∧ ¬durable «rav» i False ∧ ¬durable «rav» False t := by
  unfold durable at *
  grind

end Talmud.InitialBar
