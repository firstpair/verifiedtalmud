import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 23a:3. Rava includes siblings through either parent under both described parental-union rulings.
MODEL: Represent parentage by shared paternal and maternal identifiers in the cases addressed by this verse.
-/
namespace Talmud.SisterCriterion
open Catalog

def test (v : Person) (f m g n : Nat) := v=«rava» ∧ (f=g ∨ m=n)

theorem oneParent (f m g n : Nat) :
    (test «rava» f m g n ∧ ¬(f=g ∧ m=n)) ↔ ¬(f=g ↔ m=n) := by
  simp [test] at * <;> grind

theorem nontransitive (f m g n : Nat) (h : f≠g) (k : m≠n) :
    test «rava» f m f n ∧ test «rava» f n g n ∧ ¬test «rava» f m g n := by
  simp [test] at * <;> grind

end Talmud.SisterCriterion
