import VerifiedTalmud.Catalog

namespace Talmud.PartialMembership
open Catalog
set_option autoImplicit false

def invalid (p : Person) (s : Prop) (u n : Nat) := u=n ∨ p=«rav-chisda» ∧ s ∧ 0<u

theorem difference (s : Prop) (u n : Nat) (h : u≤n) : (invalid «rav-chisda» s u n ∧ ¬invalid «rav-ashi» s u n) ↔ s ∧ 0<u ∧ u<n := by
  have distinct : «rav-chisda» ≠ «rav-ashi» := by decide
  unfold invalid at *
  grind

theorem invariant (u n : Nat) (k : 0<n) (_h : u≤n) : (invalid «rav-chisda» True u n ↔ invalid «rav-chisda» False u n) ↔ u=0 ∨ u=n := by
  have distinct : «rav-chisda» ≠ «rav-ashi» := by decide
  unfold invalid at *
  grind

end Talmud.PartialMembership
