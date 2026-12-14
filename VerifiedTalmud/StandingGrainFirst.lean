import VerifiedTalmud.Catalog

namespace Talmud.StandingGrainFirst
open Catalog
set_option autoImplicit false

def order (p : Person) (g s : Nat) := p=«rabbi-yonatan» ∧ (g<s)

theorem no_prior_lapse (g s t : Nat) (x : order «rabbi-yonatan» g s) (h : s≤t) : g<t ∧ ¬t≤g := by
  unfold order at *
  grind

theorem between (g s : Nat) : (∃ t : Nat, order «rabbi-yonatan» g t ∧ order «rabbi-yonatan» t s) ↔ g+2≤s := by
  unfold order at *
  grind

end Talmud.StandingGrainFirst
