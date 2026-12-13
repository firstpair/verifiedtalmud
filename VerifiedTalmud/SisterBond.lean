import VerifiedTalmud.Catalog

namespace Talmud.SisterBond
open Catalog
set_option autoImplicit false

def history (p : Person) (a b c d : Nat) := p=«rabbi-avina» ∧ a<b ∧ b<c ∧ c<d

theorem prior (a b c d : Nat) (h : history «rabbi-avina» a b c d) : a<c ∧ c<d ∧ d-a≥3 := by
  unfold history at *
  grind

theorem window (a b c d k : Nat) (h : history «rabbi-avina» a b c d) : history «rabbi-avina» a (b+k) c d ↔ k<c-b := by
  unfold history at *
  grind

end Talmud.SisterBond
