import VerifiedTalmud.Catalog

namespace Talmud.WeeklySupport
open Catalog
set_option autoImplicit false

def support (p : Person) (w a c : Nat) := p=«rabbi-meir» ∧ (a=w ∧ a+c=w+w)

theorem charity (w a c : Nat) (h : support «rabbi-meir» w a c) : a=c ∧ c=w ∧ (0<c ↔ 0<w) := by
  unfold support at *
  grind

theorem estate (w a c e : Nat) (x : support «rabbi-meir» w a c) (h : a≤e) (k : e<w+w) : e-a<c ∧ e+c≥w+w := by
  unfold support at *
  grind

end Talmud.WeeklySupport
