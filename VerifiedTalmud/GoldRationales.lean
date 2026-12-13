import VerifiedTalmud.Catalog

namespace Talmud.GoldRationales
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 7:3:2.
MODELING: Separate Simon’s account of self-display and Levi’s accuser analogy. Probe logical independence without positing a ruling on other clothing. -/

def display (p : Person) (ostentation : Prop) := p=«rabbi-simon» ∧ ostentation

def accuser (p : Person) (accusing : Prop) := p=«rabbi-levi» ∧ accusing

theorem jointForce (ostentation : Prop) (accusing : Prop) : display «rabbi-simon» ostentation ∧ accuser «rabbi-levi» accusing ↔ ostentation ∧ accusing := by
  unfold display accuser at *
  grind

theorem removingDisplay (accusing : Prop) : accusing → ¬display «rabbi-simon» False ∧ accuser «rabbi-levi» accusing := by
  unfold display accuser at *
  grind

end Talmud.GoldRationales
