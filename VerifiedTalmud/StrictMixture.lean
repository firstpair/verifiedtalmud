import VerifiedTalmud.Catalog

namespace Talmud.StrictMixture
open Catalog
set_option autoImplicit false

def window (p : Person) (priests : Prop) (time pesach firstling : Nat) :=
  p = «shimon-bar-yochai» ∧ priests ∧ time < pesach ∧ time < firstling

theorem cutoff (c : Prop) (t a b : Nat) : (window «shimon-bar-yochai» c t a b ∧ ¬window «shimon-bar-yochai» c (t+1) a b) ↔ c ∧ t+1 = min a b := by
  unfold window
  rcases Classical.em c with h|h <;> simp [h] <;> omega

theorem extension (t a b d : Nat) : (window «shimon-bar-yochai» True t (a+d) b ∧ ¬window «shimon-bar-yochai» True t a b) ↔ a ≤ t ∧ t < b ∧ t < a+d := by
  unfold window at *
  grind

end Talmud.StrictMixture
