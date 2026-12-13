import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 43b:3-7. The discussion distinguishes Ulla’s thorn case from two portions with an established prohibition and from newly discovered damage.
MODEL: Test only whether an analogy can be dismissed by the two stated distinctions. Classify bare uncertainty with the claw case as on Ulla’s account. No exhaustive rule of dietary law.
-/
namespace Talmud.UllaUncertainComparisons
open Catalog

def test (v : Person) (u d f : Prop) := v=«ulla» ∧ (u ∧ ¬d ∧ ¬f)

theorem criterion (u d f : Prop) :
    test «ulla» u d f ↔ test «ulla» u d False ∧ test «ulla» u False f := by
  simp [test] at * <;> grind

theorem boundary (u d f : Prop) (p : u) (q : ¬test «ulla» u d f) :
    test «ulla» u False f ↔ d ∧ ¬f := by
  simp [test] at * <;> grind

end Talmud.UllaUncertainComparisons
