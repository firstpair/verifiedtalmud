import VerifiedTalmud.Catalog

namespace Talmud.MeritCost
open Catalog
set_option autoImplicit false

def outcome (p : Person) (m : Prop) (a b : Nat) := p=«rabbi-yannai» ∧ ((m → b<a) ∧ (¬m → b=a))

theorem dilemma (m n : Prop) (a b c : Nat) (x : outcome «rabbi-yannai» m a b) (y : outcome «rabbi-yannai» n b c) : (a=c ↔ ¬m ∧ ¬n) ∧ (m ∨ n → c<a) := by
  unfold outcome at *
  grind

theorem twice (a b c : Nat) (x : outcome «rabbi-yannai» True a b) (y : outcome «rabbi-yannai» True b c) : 2≤a-c ∧ ¬outcome «rabbi-yannai» True c a := by
  unfold outcome at *
  grind

end Talmud.MeritCost
