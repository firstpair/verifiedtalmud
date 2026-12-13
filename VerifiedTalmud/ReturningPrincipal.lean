import VerifiedTalmud.Catalog

namespace Talmud.ReturningPrincipal
open Catalog
set_option autoImplicit false

/-! DISPUTE: witnessed appointment, no other authorization.
MODEL: elapsed time since handing over the full amount. -/
def released (p : Person) (elapsed arrival : Nat) :=
  p = «rav-chisda» ∨ (p = «rabbah-b-nachmani» ∧ arrival ≤ elapsed)

theorem gap (n a : Nat) :
    (released «rav-chisda» n a ∧ ¬released «rabbah-b-nachmani» n a) ↔ n < a := by
  simp [released,show «rabbah-b-nachmani» ≠ «rav-chisda» by decide]

theorem agreement_all (a : Nat) :
    (∀ n, released «rav-chisda» n a ↔ released «rabbah-b-nachmani» n a) ↔ a = 0 := by
  simp [released,show «rabbah-b-nachmani» ≠ «rav-chisda» by decide]
  constructor
  · intro h
    have := h 0
    omega
  · intros
    omega

theorem crossing (n d a : Nat) :
    (¬released «rabbah-b-nachmani» n a ∧ released «rabbah-b-nachmani» (n+d) a)
      ↔ n < a ∧ a-n ≤ d := by
  simp [released,show «rabbah-b-nachmani» ≠ «rav-chisda» by decide]
  omega

end Talmud.ReturningPrincipal
