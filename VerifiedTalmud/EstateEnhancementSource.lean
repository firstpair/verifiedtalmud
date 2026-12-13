import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 143b:8-9. Rava limits communal gains to appreciation attributable to the estate.
MODEL: Assume a positive gain classified wholly as personal or estate-generated. A prior declaration reserves the gain, and personal effort suffices without declaration.
-/
namespace Talmud.EstateEnhancementSource
open Catalog

def test (v : Person) (d p : Prop) (g x : Nat) := v=«rava» ∧ (0<g ∧ ((d ∨ p) ∧ x=0 ∨ ¬d ∧ ¬p ∧ x=g))

theorem criterion (p : Prop) (g x : Nat) (q : test «rava» False p g x) :
    (test «rava» True p g x ↔ p) := by
  simp [test] at * <;> grind

theorem boundary (d p : Prop) (g x y : Nat) (q : test «rava» d p g x) (h : test «rava» d (¬p) g y) :
    x+y≤g ∧ (x+y=g ↔ ¬d) := by
  simp [test] at * <;> grind

end Talmud.EstateEnhancementSource
