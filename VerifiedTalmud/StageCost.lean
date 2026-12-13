import VerifiedTalmud.Catalog

namespace Talmud.StageCost
open Catalog
set_option autoImplicit false

def status (p : Person) (g s t : Nat) (r : Prop) := g≤s ∧ (p=«rabbi-yehudah-b-ilai» ∧ (r ↔ t≤g) ∨ p=«shimon-bar-yochai» ∧ (r ↔ t≤s))

theorem separate (g s t : Nat) (r : Prop) (x : status «rabbi-yehudah-b-ilai» g s t r) : (¬status «shimon-bar-yochai» g s t r ↔ g<t ∧ t≤s) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold status at *
  grind

theorem asymmetry (g s t : Nat) (a b : Prop) (x : status «rabbi-yehudah-b-ilai» g s t a) (y : status «shimon-bar-yochai» g s t b) : (a → b) ∧ (¬b → s<t) := by
  have distinct : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold status at *
  grind

end Talmud.StageCost
