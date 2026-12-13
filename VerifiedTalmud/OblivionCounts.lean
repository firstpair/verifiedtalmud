import VerifiedTalmud.Catalog

namespace Talmud.OblivionCounts
open Catalog
set_option autoImplicit false

def contrast (p : Person) (n a b : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (0<n ∧ a=n ∧ b=1)

theorem disagreement (n a b : Nat) (h : contrast «rabbi-eliezer-b-hyrcanus» n a b) : a>b ↔ n>1 := by
  unfold contrast at *
  grind

theorem doubled (n a b : Nat) (h : contrast «rabbi-eliezer-b-hyrcanus» n a b) : contrast «rabbi-eliezer-b-hyrcanus» (2*n) (2*a) b ∧ ¬contrast «rabbi-eliezer-b-hyrcanus» (2*n) (2*a) (2*b) := by
  unfold contrast at *
  grind

end Talmud.OblivionCounts
