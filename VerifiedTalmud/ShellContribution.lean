import VerifiedTalmud.Catalog

namespace Talmud.ShellContribution
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 10:6:9.
MODELING: Huna counts shells toward the permitted side. Apply only under Zeira’s comparable preparation conditions and leave the required ratio as a parameter. -/

def enough (p : Person) (edible : Nat) (shell : Nat) (needed : Nat) := p=«rav-huna» ∧ needed≤edible+shell

theorem criticalContribution (edible : Nat) (shell : Nat) (needed : Nat) : enough «rav-huna» edible shell needed ∧ edible<needed ↔ 0<needed-edible ∧ needed-edible≤shell := by
  unfold enough at *
  grind

theorem minimumAddition (edible : Nat) (shell : Nat) (needed : Nat) : enough «rav-huna» edible (needed-edible) needed ∧ (enough «rav-huna» edible shell needed → needed-edible≤shell) := by
  unfold enough at *
  grind

end Talmud.ShellContribution
