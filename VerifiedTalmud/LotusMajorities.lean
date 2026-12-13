import VerifiedTalmud.Catalog

namespace Talmud.LotusMajorities
open Catalog

/- SOURCE: Jerusalem Talmud Demai 1:1:15.
MODELING: Model Jeremiah’s majority challenge and the local reply by adding outside exempt fruit to the second group only. Compare strict majorities. -/

def regional (kept : Nat) (other : Nat) := other<kept

def globalTest (p : Person) (kept : Nat) (other : Nat) (outside : Nat) := p=«rabbi-yirmeyah» ∧ kept<other+outside

theorem reversal (kept : Nat) (other : Nat) (outside : Nat) : regional kept other → (globalTest «rabbi-yirmeyah» kept other outside ↔ kept-other<outside) := by
  unfold regional globalTest at *
  grind

theorem tiePoint (kept : Nat) (other : Nat) : regional kept other → ¬globalTest «rabbi-yirmeyah» kept other (kept-other) ∧ globalTest «rabbi-yirmeyah» kept other (kept-other+1) := by
  unfold regional globalTest at *
  grind

end Talmud.LotusMajorities
