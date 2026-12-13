import VerifiedTalmud.Catalog

namespace Talmud.ContinuingCorrection
open Catalog
set_option autoImplicit false

def ongoing (p : Person) (s e l : Nat) := (p=«rava» ∨ p=«rabbi-yochanan-b-napacha») ∧ s≤e ∧ e<l

theorem remaining (s e l k : Nat) (a : ongoing «rava» s e l) : ongoing «rabbi-yochanan-b-napacha» s (e+k) l ↔ k<l-e := by
  have distinct : «rava» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold ongoing at *
  grind

theorem intermediate (s e l m : Nat) (x : ongoing «rabbi-yochanan-b-napacha» s e l) (h : s≤m ∧ m≤e) : ongoing «rava» s m l ∧ l-m≥l-e := by
  have distinct : «rava» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold ongoing at *
  grind

end Talmud.ContinuingCorrection
