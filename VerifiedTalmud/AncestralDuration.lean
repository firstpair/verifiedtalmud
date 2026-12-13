import VerifiedTalmud.Catalog

namespace Talmud.AncestralDuration
open Catalog
set_option autoImplicit false

def cutoff (p : Person) (d e h : Nat) := (p=«shmuel-(amora)» ∧ d≤h) ∨ (p=«rabbi-yehoshua-b-levi» ∧ d≤e)

theorem gap (d e h : Nat) : (cutoff «shmuel-(amora)» d e h ∧ ¬cutoff «rabbi-yehoshua-b-levi» d e h) ↔ e<d ∧ d≤h := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold cutoff at *
  grind

theorem common (d e h : Nat) : (cutoff «shmuel-(amora)» d e h ∧ cutoff «rabbi-yehoshua-b-levi» d e h) ↔ d≤min e h := by
  have distinct : «shmuel-(amora)» ≠ «rabbi-yehoshua-b-levi» := by decide
  unfold cutoff at *
  grind

end Talmud.AncestralDuration
