import VerifiedTalmud.Catalog

namespace Talmud.OliveIndicators
open Catalog
set_option autoImplicit false

def marker (p : Person) (s f t : Prop) (n : Nat) := p=«rabbi-chiyya» ∧ ((s ∧ n=1) ∨ (¬s ∧ f ∧ n=2) ∨ (¬s ∧ ¬f ∧ t ∧ n=3))

theorem fallback (s f t : Prop) (n : Nat) (x : marker «rabbi-chiyya» s f t n) : (n>1 ↔ ¬s) ∧ (n=3 ↔ ¬s ∧ ¬f) := by
  unfold marker at *
  grind

theorem priority (s f t : Prop) (n : Nat) (x : marker «rabbi-chiyya» s f t n) : (marker «rabbi-chiyya» s (¬f) t n ↔ s) ∧ (marker «rabbi-chiyya» s f (¬t) n ↔ n<3) := by
  unfold marker at *
  grind

end Talmud.OliveIndicators
