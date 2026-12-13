import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 63b:5. Rava reads the same expression as excluding in an inclusive context and including in an exclusive one.
MODEL: Track the direction of the contextual phrase and of the disputed expression for these two examples only.
-/
namespace Talmud.ContextualInclusion
open Catalog

def test (v : Person) (c l : Prop) := v=«rava» ∧ ((l ↔ ¬c))

theorem criterion (c d l : Prop) (h : test «rava» c l) (k : test «rava» d l) :
    c ↔ d := by
  simp [test] at * <;> grind

theorem boundary (c d l m : Prop) (h : test «rava» c l) (k : test «rava» d m) :
    (c ↔ ¬d) ↔ (l ↔ ¬m) := by
  simp [test] at * <;> grind

end Talmud.ContextualInclusion
