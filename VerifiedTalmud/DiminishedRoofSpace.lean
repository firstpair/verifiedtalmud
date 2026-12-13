import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 18a:5. Abaye contrasts suitable branches with unfit fillers in the three-handbreadth opening of a large or minimal sukkah.
MODEL: Track positive partial narrowing of the gap and only the validity of that reduction.
-/
namespace Talmud.DiminishedRoofSpace
open Catalog

def test (v : Person) (large suitable : Prop) (remaining : Nat) := v=«abaye» ∧ remaining<3 ∧ (large ∨ suitable)

theorem criterion (s : Prop) (r : Nat) :
    test «abaye» True s r ∧ ¬test «abaye» False s r ↔ ¬s ∧ r<3 := by
  simp [test] at * <;> grind

theorem boundary (l : Prop) (r : Nat) :
    (∀ s : Prop, test «abaye» l s r) ↔ l ∧ r<3 := by
  constructor
  · intro h
    have := h False
    simp [test] at * <;> grind
  · intro h s
    simp [test] at * <;> grind

end Talmud.DiminishedRoofSpace
