import VerifiedTalmud.Catalog

namespace Talmud.AirwayLimit
open Catalog
set_option autoImplicit false

def scope (p : Person) (w e u : Nat) (l : Prop) := p=«rava» ∧ (w<e ∧ e<u ∧ l)

theorem fit (w e u : Nat) (x : scope «rava» w e u True) : w+2≤u ∧ ¬scope «rava» w e u False := by
  unfold scope at *
  grind

theorem insert (w u : Nat) : (∃ e, scope «rava» w e u True) ↔ w+2≤u := by
  unfold scope
  constructor
  · grind
  · intro h
    exact ⟨w+1, rfl, by omega, by omega, trivial⟩

end Talmud.AirwayLimit
