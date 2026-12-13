import VerifiedTalmud.Catalog

namespace Talmud.WarningOrder
open Catalog
set_option autoImplicit false

def sequence (p : Person) (w d n : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (w<d ∧ d<n)

theorem before (w d n : Nat) (x : sequence «rabbi-eliezer-b-hyrcanus» w d n) : w+2≤n ∧ ¬(n≤d) := by
  unfold sequence at *
  grind

theorem alternative (w d n : Nat) (a b : Prop) (x : sequence «rabbi-eliezer-b-hyrcanus» w d n) (h : a → n≤d) (k : a ∨ b) : ¬a ∧ b := by
  unfold sequence at *
  grind

end Talmud.WarningOrder
