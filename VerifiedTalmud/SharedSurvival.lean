import VerifiedTalmud.Catalog

namespace Talmud.SharedSurvival
open Catalog
set_option autoImplicit false

def continuity (p : Person) (b o n : Nat) := p=«shimon-b-azzai» ∧ (b+o≥n)

theorem others (o n : Nat) : continuity «shimon-b-azzai» 0 o n ↔ (∀ b : Nat, continuity «shimon-b-azzai» b o n) := by
  unfold continuity
  constructor
  · intro h b
    grind
  · intro h
    exact h 0

theorem limit (b o n : Nat) (h : continuity «shimon-b-azzai» b o n) (x : ¬continuity «shimon-b-azzai» 0 o n) : 0<n-o ∧ n-o≤b := by
  unfold continuity at *
  grind

end Talmud.SharedSurvival
