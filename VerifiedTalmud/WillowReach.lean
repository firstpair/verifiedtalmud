import VerifiedTalmud.Catalog

namespace Talmud.WillowReach
open Catalog
set_option autoImplicit false

def reach (p : Person) (g b h : Nat) := p=«mar-zutra» ∧ (b≤g ∧ (h=0 ∨ h=1) ∧ (if h=0 then g else b)≤11)

theorem placement (g b h : Nat) (x : reach «mar-zutra» g b h) (k : 11<g) : h=1 ∧ b≤11 ∧ b<g := by
  unfold reach at *
  grind

theorem margin (g b h : Nat) (x : reach «mar-zutra» g b h) (k : 11<g) : g-11≤g-b ∧ (g-11=g-b ↔ b=11) := by
  unfold reach at *
  grind

end Talmud.WillowReach
