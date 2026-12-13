import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 28b:3-4. Neḥunya’s entry prayer includes avoiding both directions of error about purity.
MODEL: Consider determinate binary judgments only, with an explicit judgment in every case.
-/
namespace Talmud.StudyHallErrors
open Catalog

def test (v : Person) (pure declared : Nat → Prop) := v=«rabbi-nehunya-b-hakanah» ∧ ∀ i, ¬(pure i ∧ ¬declared i) ∧ ¬(¬pure i ∧ declared i)

theorem criterion (a b : Nat → Prop) (_h : test «rabbi-nehunya-b-hakanah» a b) :
    ∀ i, a i ↔ b i := by
  simp [test] at * <;> grind

theorem boundary (a b c : Nat → Prop) (_h : test «rabbi-nehunya-b-hakanah» a b) (_k : test «rabbi-nehunya-b-hakanah» a c) :
    ∀ i, b i ↔ c i := by
  simp [test] at * <;> grind

end Talmud.StudyHallErrors
