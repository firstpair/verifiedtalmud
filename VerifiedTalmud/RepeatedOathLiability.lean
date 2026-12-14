import VerifiedTalmud.Catalog

namespace Talmud.RepeatedOathLiability
open Catalog
set_option autoImplicit false

def repeatCount (n q : Nat) (f : Prop) := (0<n ∧ (f ∧ q=1 ∨ ¬f ∧ q=n))

theorem increase (n a b : Nat) (x : repeatCount n a True) (y : repeatCount n b False) : a≤b ∧ b-a=n-1 := by
  unfold repeatCount at *
  grind

theorem diagnose (n q : Nat) (f : Prop) (x : repeatCount n q f) (h : 1<q) : ¬f ∧ q=n ∧ ¬(repeatCount n q True) := by
  unfold repeatCount at *
  grind

end Talmud.RepeatedOathLiability
