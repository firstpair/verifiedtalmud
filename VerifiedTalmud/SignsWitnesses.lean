import VerifiedTalmud.Catalog

namespace Talmud.SignsWitnesses
open Catalog
set_option autoImplicit false

def proofCount (p : Person) (a b : Nat) := p=«rabbi-haggai» ∧ (2≤a ∧ 2≤b)

theorem minimum (a b : Nat) (h : proofCount «rabbi-haggai» a b) : 4≤a+b ∧ (a+b=4 → a=b) := by
  unfold proofCount at *
  grind

theorem aggregate (a b : Nat) (h : a+b=4) : proofCount «rabbi-haggai» a b ↔ a=b := by
  unfold proofCount at *
  grind

end Talmud.SignsWitnesses
