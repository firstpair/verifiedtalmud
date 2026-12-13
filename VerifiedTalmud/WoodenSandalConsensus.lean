import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 103b:8. Samuel invokes Rabbi Meir’s wood precedent while his father supplies a leather cover to obtain consensus.
MODEL: Let l indicate leather and m selection of Meir. The precedent is sufficient for Meir, and the father’s reconstruction requires the cover regardless of authority. Test grounds rather than exhaustive validity.
-/
namespace Talmud.WoodenSandalConsensus
open Catalog

def test (v : Person) (l m : Prop) := (v=«shmuel-(amora)» ∧ m) ∨ (v=«avuha-di-shmuel» ∧ l)

theorem criterion (l m : Prop) :
    test «shmuel-(amora)» l m ∧ ¬test «avuha-di-shmuel» l m ↔ m ∧ ¬l := by
  simp [test,«shmuel-(amora)»,«avuha-di-shmuel»] at * <;> grind

theorem boundary (l : Prop) :
    ((test «shmuel-(amora)» l True ∨ test «avuha-di-shmuel» l True) ∧ (test «shmuel-(amora)» l False ∨ test «avuha-di-shmuel» l False)) ↔ l := by
  simp [test,«shmuel-(amora)»,«avuha-di-shmuel»] at * <;> grind

end Talmud.WoodenSandalConsensus
