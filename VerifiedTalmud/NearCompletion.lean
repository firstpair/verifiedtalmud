import VerifiedTalmud.Catalog

namespace Talmud.NearCompletion
open Catalog
set_option autoImplicit false

def cutoff (p : Person) (f g d : Nat) := (p=«rabbi-meir» ∧ d=f+1) ∨ (p=«shimon-bar-yochai» ∧ d=g)

theorem same (f g d : Nat) (a : cutoff «rabbi-meir» f g d) : cutoff «shimon-bar-yochai» f g d ↔ g=f+1 := by
  have distinct : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold cutoff at *
  grind

theorem gap (f g d e : Nat) (a : cutoff «rabbi-meir» f g d) (b : cutoff «shimon-bar-yochai» f g e) : d+1=e ↔ f+2=g := by
  have distinct : «rabbi-meir» ≠ «shimon-bar-yochai» := by decide
  unfold cutoff at *
  grind

end Talmud.NearCompletion
