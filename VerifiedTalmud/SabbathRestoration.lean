import VerifiedTalmud.Catalog

namespace Talmud.SabbathRestoration
open Catalog
set_option autoImplicit false

def returnDay (p : Person) (d : Nat) (h s : Prop) := p=«shimon-bar-yochai» ∧ (1≤d ∧ (h ↔ 2≤d) ∧ (s ↔ 3≤d))

theorem interval (d : Nat) (h s : Prop) (x : returnDay «shimon-bar-yochai» d h s) : (h ∧ ¬s ↔ d=2) ∧ (s → h) := by
  unfold returnDay at *
  grind

theorem lag (d : Nat) (h s a b : Prop) (x : returnDay «shimon-bar-yochai» d h s) (y : returnDay «shimon-bar-yochai» (d+1) a b) : (h ↔ b) ∧ a ∧ (¬s → d≤2) := by
  unfold returnDay at *
  grind

end Talmud.SabbathRestoration
