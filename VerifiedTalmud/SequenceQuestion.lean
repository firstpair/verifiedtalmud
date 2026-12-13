import VerifiedTalmud.Catalog

namespace Talmud.SequenceQuestion
open Catalog
set_option autoImplicit false

def orders (a b x y : Nat) := (a<b ∧ y<x)

theorem identity (a b x y : Nat) (h : orders a b x y) : ¬(a=x ∧ b=y) := by
  unfold orders at *
  grind

theorem shift (a b x y k : Nat) (h : orders a b x y) : ¬(x=a+k ∧ y=b+k) := by
  unfold orders at *
  grind

end Talmud.SequenceQuestion
