import VerifiedTalmud.Catalog

namespace Talmud.ChoiceProduce
open Catalog
set_option autoImplicit false

def qualify (k q t : Prop) := (k ∧ q ∧ t)

theorem timing (k q : Prop) : (qualify k q True ∧ ¬ qualify k q False) ↔ k ∧ q := by
  unfold qualify at *
  grind

theorem limits (k q t : Prop) (x : k) (h : ¬ qualify k q t) : (t → ¬q) ∧ (q → ¬t) ∧ ¬(qualify k True t ∧ qualify k q True) := by
  unfold qualify at *
  grind

end Talmud.ChoiceProduce
