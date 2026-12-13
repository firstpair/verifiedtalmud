import VerifiedTalmud.Catalog

namespace Talmud.UncertainBed
open Catalog
set_option autoImplicit false

def award (l h d : Nat) (e : Prop) := (l≤h ∧ ((e ∧ d=h) ∨ (¬e ∧ d=l)))

theorem difference (l h d : Nat) (x : award l h d False) : (¬award l h d True ↔ l<h) ∧ d≤h := by
  unfold award at *
  grind

theorem premium (l h d : Nat) (e : Prop) (x : award l h d e) : (l<d ↔ e ∧ l<h) ∧ (d-l≤h-l) := by
  unfold award at *
  grind

end Talmud.UncertainBed
