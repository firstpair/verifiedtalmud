import VerifiedTalmud.Catalog

namespace Talmud.PeahException
open Catalog

/- SOURCE: Jerusalem Talmud Peah 2:5:6–7.
MODELING: The name identifies Phineas’s question about extending the Temple analogy. Assume the remainder is harvested after redemption and would otherwise qualify. Test a possible analogy against the cited geographic exclusion. -/

def counted (question : Person) (analog abroad : Bool) (total exempt : Nat) :=
  if question=«rabbi-pinchas» ∧ (analog=true ∨ abroad=false) then total-exempt else 0

theorem difference (a : Bool) (n e : Nat) : (counted «rabbi-pinchas» true a n e ≠ counted «rabbi-pinchas» false a n e) ↔ a=true ∧ e<n := by
  cases a <;> simp [counted] <;> omega

theorem quarters (n : Nat) : counted «rabbi-pinchas» false false (4*n) n = 3*n ∧ counted «rabbi-pinchas» false true (4*n) n = 0 := by
  simp [counted] <;> omega

end Talmud.PeahException
