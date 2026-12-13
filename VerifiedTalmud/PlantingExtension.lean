import VerifiedTalmud.Catalog

namespace Talmud.PlantingExtension
open Catalog
set_option autoImplicit false

def extra (p : Person) (d : Nat) (u : Prop) := p=«rabbi-elazar-b-pedat» ∧ (d<30 ∧ ¬u)

theorem question (d : Nat) (u : Prop) (x : extra «rabbi-elazar-b-pedat» d u) : d≤29 ∧ ¬extra «rabbi-elazar-b-pedat» d True := by
  unfold extra at *
  grind

theorem last (d : Nat) (u : Prop) (h : extra «rabbi-elazar-b-pedat» d u) : ¬extra «rabbi-elazar-b-pedat» (d+1) u ↔ d=29 := by
  unfold extra at *
  grind

end Talmud.PlantingExtension
