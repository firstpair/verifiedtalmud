import VerifiedTalmud.Catalog

namespace Talmud.TimnaObjection
open Catalog
set_option autoImplicit false

def priority (p : Person) (t g : Nat) (m : Prop) := p=«rabbi-shmuel-b-nahmani» ∧ ((t≠g ∧ (¬m → g<t)))

theorem chronology (t g : Nat) (x : t<g) : priority «rabbi-shmuel-b-nahmani» t g True ∧ ¬priority «rabbi-shmuel-b-nahmani» t g False := by
  unfold priority at *
  grind

theorem challenge (t g : Nat) (m : Prop) (h : priority «rabbi-shmuel-b-nahmani» t g m) : (priority «rabbi-shmuel-b-nahmani» g t m ↔ m) ∧ (¬m → ¬priority «rabbi-shmuel-b-nahmani» g t m) := by
  unfold priority at *
  grind

end Talmud.TimnaObjection
