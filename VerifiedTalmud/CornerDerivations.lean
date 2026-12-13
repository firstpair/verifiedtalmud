import VerifiedTalmud.Catalog

namespace Talmud.CornerDerivations
open Catalog
set_option autoImplicit false

def counted (p : Person) (a b c : Nat) := p=«shimon-bar-yochai» ∧ (a=2 ∧ b=2 ∧ c=a+b)

theorem joint (a b c : Nat) (h : counted «shimon-bar-yochai» a b c) : c=4 ∧ a<c ∧ b<c := by
  unfold counted at *
  grind

theorem partialCount (a b c : Nat) (x : counted «shimon-bar-yochai» a b c) : c-a=b ∧ ¬counted «shimon-bar-yochai» a 0 c := by
  unfold counted at *
  grind

end Talmud.CornerDerivations
