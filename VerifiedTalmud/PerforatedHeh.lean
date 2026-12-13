import VerifiedTalmud.Catalog

namespace Talmud.PerforatedHeh
open Catalog
set_option autoImplicit false

def fit (p : Person) (h : Prop) (r y : Nat) := p=«rav-zera» ∧ (h ∨ y≤r)

theorem separate (h : Prop) (r y : Nat) : (fit «rav-zera» h r y ∧ ¬h) ↔ ¬h ∧ y≤r := by
  unfold fit at *
  grind

theorem extra (r y k : Nat) (x : fit «rav-zera» False r y) : (fit «rav-zera» False (r-k) y ↔ k≤r-y ∨ y=0) ∧ fit «rav-zera» True (r-k) y := by
  unfold fit at *
  grind

end Talmud.PerforatedHeh
