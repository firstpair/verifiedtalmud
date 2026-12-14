import VerifiedTalmud.Catalog

/-!
SOURCE: Arakhin 24b:2-4. Rav and Shmuel read the starting year differently and correspondingly locate the following period.
MODEL: Count years from the Jubilee at zero. Use a selector for the opening year versus the first year after that opening. No redemption price is modeled.
-/
namespace Talmud.JubileeOpeningOffsets
open Catalog

def test (v : Person) (p : Prop) (x : Nat) := v=«rav» ∧ (p ∧ x=0 ∨ ¬p ∧ x=1) ∨ v=«shmuel-(amora)» ∧ (p ∧ x=1 ∨ ¬p ∧ x=2)

theorem criterion (p : Prop) (x : Nat) :
    test «rav» p x ↔ test «shmuel-(amora)» p (x+1) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (p q : Prop) (x : Nat) :
    test «rav» p x ∧ test «shmuel-(amora)» q x ↔ ¬p ∧ q ∧ x=1 := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.JubileeOpeningOffsets
