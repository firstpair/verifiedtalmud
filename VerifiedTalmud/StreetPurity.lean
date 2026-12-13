import VerifiedTalmud.Catalog

namespace Talmud.StreetPurity
open Catalog
set_option autoImplicit false

def road (p : Person) (f m c : Prop) := p=«rabbi-yose-b-chalafta» ∧ ((f → (c ↔ m)) ∧ (¬f → (c ↔ ¬m)))

theorem season (f m a c : Prop) (x : road «rabbi-yose-b-chalafta» f m a) (y : road «rabbi-yose-b-chalafta» (¬f) m c) : a ↔ ¬c := by
  unfold road at *
  by_cases z : f <;> simp [z] at * <;> grind

theorem double (f m a b : Prop) (x : road «rabbi-yose-b-chalafta» f m a) (y : road «rabbi-yose-b-chalafta» (¬f) (¬m) b) : (a ↔ b) ∧ (a ↔ (f ↔ m)) := by
  unfold road at *
  by_cases z : f <;> simp [z] at * <;> grind

end Talmud.StreetPurity
