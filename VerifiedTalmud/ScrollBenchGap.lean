import VerifiedTalmud.Catalog

namespace Talmud.ScrollBenchGap
open Catalog
set_option autoImplicit false

def bench (p : Person) (h : Nat) := p=«rav-zera» ∧ (0<h)

theorem slight (h u : Nat) : (bench «rav-zera» h ∧ ¬(u≤h)) ↔ 0<h ∧ h<u := by
  unfold bench at *
  grind

theorem remaining (h u k : Nat) (x : bench «rav-zera» h) (y : h<u) : bench «rav-zera» (h+k) ∧ (u≤h+k ↔ u-h≤k) := by
  unfold bench at *
  grind

end Talmud.ScrollBenchGap
