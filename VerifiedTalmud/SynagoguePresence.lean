import VerifiedTalmud.Catalog

namespace Talmud.SynagoguePresence
open Catalog
set_option autoImplicit false

def presence (a b c d : Nat) := (a≤b ∧ b≤c ∧ c≤d)

theorem duration (a b c d : Nat) (x : presence a b c d) : c-b≤d-a ∧ (c-b=d-a ↔ a=b ∧ c=d) := by
  unfold presence at *
  grind

theorem overlap (a b c d e f : Nat) (x : presence a b c d) (y : presence a e f d) (h : c≤e) : (c-b)+(f-e)≤d-a ∧ (c<e → (c-b)+(f-e)<d-a) := by
  unfold presence at *
  grind

end Talmud.SynagoguePresence
