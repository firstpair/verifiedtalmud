import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Batra 10:10:3. Rav requires the earlier date in the new document and Samuel dispenses with its mention.
MODEL: Test the dating requirement alone for a chronologically possible replacement.
-/
namespace Talmud.DuplicateDebtDate
open Catalog

def test (v : Person) (d : Prop) (x y : Nat) := x≤y ∧ (v=«rav» ∧ d ∨ v=«shmuel-(amora)»)

theorem criterion (d : Prop) (x y : Nat) :
    test «shmuel-(amora)» d x y ∧ ¬test «rav» d x y ↔ x≤y ∧ ¬d := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (d : Prop) (x y z : Nat) (h : test «rav» d x y) (k : test «shmuel-(amora)» False y z) :
    test «rav» d x z ∧ test «shmuel-(amora)» False x z := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.DuplicateDebtDate
