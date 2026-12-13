import VerifiedTalmud.Catalog

namespace Talmud.NewMoonDistraction
open Catalog
set_option autoImplicit false

def firstAccount (p : Person) (a b : Nat) := p=«ema-shalom» ∧ ((a=29 ∨ a=30) ∧ (b=29 ∨ b=30) ∧ a≠b)

theorem offset (a b : Nat) (h : firstAccount «ema-shalom» a b) : a+1=b ∨ b+1=a := by
  unfold firstAccount at *
  grind

theorem recovery (a b c : Nat) (h : firstAccount «ema-shalom» a b) (k : firstAccount «ema-shalom» a c) : b=c ∧ a+b=59 := by
  unfold firstAccount at *
  grind

end Talmud.NewMoonDistraction
