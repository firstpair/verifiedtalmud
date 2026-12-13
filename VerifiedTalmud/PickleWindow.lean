import VerifiedTalmud.Catalog

namespace Talmud.PickleWindow
open Catalog
set_option autoImplicit false

def pickles (p : Person) (a b c t n : Nat) := p=«rabban-gamliel» ∧ (a≤b ∧ b≤c ∧ ((t<a ∧ n=3) ∨ (a≤t ∧ t<b ∧ n=2) ∨ (b≤t ∧ t<c ∧ n=1) ∨ (c≤t ∧ n=0)))

theorem partialUse (a b c t n : Nat) (x : pickles «rabban-gamliel» a b c t n) : (0<n ∧ n<3 ↔ a≤t ∧ t<c) := by
  unfold pickles at *
  grind

theorem later (a b c t n u v : Nat) (x : pickles «rabban-gamliel» a b c t n) (y : pickles «rabban-gamliel» a b c u v) (h : t≤u) : v≤n ∧ (n=3 ∧ v=0 → t<a ∧ c≤u) := by
  unfold pickles at *
  grind

end Talmud.PickleWindow
