import VerifiedTalmud.Catalog

namespace Talmud.EveningWork
open Catalog
set_option autoImplicit false

def complete (p : Person) (t e : Nat) := p=«rav-zera» ∧ t≤e

theorem delay (t e k : Nat) (h : complete «rav-zera» t e) : complete «rav-zera» (t+k) e ↔ k≤e-t := by
  unfold complete at *
  grind

theorem combine (t u e : Nat) : complete «rav-zera» (max t u) e ↔ complete «rav-zera» t e ∧ complete «rav-zera» u e := by
  unfold complete at *
  grind

end Talmud.EveningWork
