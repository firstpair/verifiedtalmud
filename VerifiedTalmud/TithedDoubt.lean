import VerifiedTalmud.Catalog

namespace Talmud.TithedDoubt
open Catalog
set_option autoImplicit false

def precedent (p : Person) (f g : Nat) (v : Prop) := p=«shimon-bar-yochai» ∧ (g<f ∨ (f=g ∧ v))

theorem balance (f : Nat) (v : Prop) : (precedent «shimon-bar-yochai» f f v ↔ v) ∧ (¬precedent «shimon-bar-yochai» f f False ∧ precedent «shimon-bar-yochai» f f True) := by
  unfold precedent at *
  grind

theorem fragility (f g h k : Nat) (x : f=g) : (precedent «shimon-bar-yochai» (f+h) (g+k) False ↔ k<h) ∧ (precedent «shimon-bar-yochai» (f+h) (g+k) True ↔ k≤h) := by
  unfold precedent at *
  grind

end Talmud.TithedDoubt
