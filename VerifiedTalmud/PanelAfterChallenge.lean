import VerifiedTalmud.Catalog

namespace Talmud.PanelAfterChallenge
open Catalog
set_option autoImplicit false

def panel (p : Person) (c : Prop) (n : Nat) := (p=«rava» ∨ p=«rav-hiyya-b-avin») ∧ ((c ∧ n=23) ∨ (¬c ∧ n=3))

theorem difference (m n : Nat) (x : panel «rava» False m) (y : panel «rav-hiyya-b-avin» True n) : n=m+20 ∧ m<n := by
  have distinct : «rava» ≠ «rav-hiyya-b-avin» := by decide
  unfold panel at *
  grind

theorem consistent (c d : Prop) (m n : Nat) (x : panel «rava» c m) (y : panel «rav-hiyya-b-avin» d n) : m=n ↔ (c ↔ d) := by
  have distinct : «rava» ≠ «rav-hiyya-b-avin» := by decide
  unfold panel at *
  grind

end Talmud.PanelAfterChallenge
