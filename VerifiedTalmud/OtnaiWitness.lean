import VerifiedTalmud.Catalog

namespace Talmud.OtnaiWitness
open Catalog
set_option autoImplicit false

def report (p judge : Person) (n : Nat) (d : Prop) := judge=«rabban-gamliel» ∧ (p=«abaye» ∧ n=1 ∧ ¬d ∨ p=«rava» ∧ n=2 ∧ d)

theorem incompatible (n m : Nat) (d e : Prop) (x : report «abaye» «rabban-gamliel» n d) (y : report «rava» «rabban-gamliel» m e) : n+1=m ∧ ¬d ∧ e := by
  have h₁ : «abaye» ≠ «rava» := by decide
  unfold report at *
  grind

theorem resolve (p : Person) (n : Nat) (d : Prop) (h : report p «rabban-gamliel» n d) : (n=2 ↔ d) ∧ (p=«abaye» ↔ ¬d) := by
  have h₁ : «abaye» ≠ «rava» := by decide
  unfold report at *
  grind

end Talmud.OtnaiWitness
