import VerifiedTalmud.Catalog

namespace Talmud.FestivalProducts
open Catalog
set_option autoImplicit false

def barred (m p u : Nat) := m<p ∧ p<u

theorem delay (m p u k : Nat) (h : barred m p u) : barred m p (u+k) ∧ (barred (m+k) p u ↔ k<p-m) := by
  unfold barred at *
  grind

theorem interval (m p u : Nat) (x : barred m p u) : u-m=(p-m)+(u-p) ∧ u-m≥2 := by
  unfold barred at *
  grind

end Talmud.FestivalProducts
