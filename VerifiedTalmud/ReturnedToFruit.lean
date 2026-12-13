import VerifiedTalmud.Catalog

namespace Talmud.ReturnedToFruit
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:1:15.
MODELING: For the described case of organisms now within the fruit, compare current position with the history test in Rav's account. Count even the reported exit to the rim. -/

def history (p : Person) (inside : Prop) (edge : Prop) (exited : Prop) (barred : Prop) := p=rav ∧ (edge → exited) ∧ (inside → (barred ↔ exited))

def location (inside : Prop) (barred : Prop) := inside → ¬barred

theorem rimIsEnough (inside : Prop) (edge : Prop) (exited : Prop) (barred : Prop) : history rav inside edge exited barred → inside → edge → barred ∧ ¬location inside barred := by
  unfold history location at *
  grind

theorem limitsOfReconstruction (inside : Prop) (edge : Prop) (exited : Prop) (barred : Prop) : history rav inside edge exited barred → inside → (¬barred → ¬edge) ∧ (barred → history rav inside False exited barred) := by
  unfold history at *
  grind

end Talmud.ReturnedToFruit
