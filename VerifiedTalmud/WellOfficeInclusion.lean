import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 91b:2. Rav extends appointment from heaven even to the lowly office at a well.
MODEL: Compare a proposed rank cutoff for appointments with the stated least example. Use rank zero for that example and include all higher ranks.
-/
namespace Talmud.WellOfficeInclusion
open Catalog

def test (v : Person) (k n : Nat) := v=«rav» ∧ (k≤n)

theorem criterion (k n : Nat) :
    (test «rav» k 0 → test «rav» k n) ∧ (¬test «rav» k n → ¬test «rav» k 0) := by
  simp [test] at * <;> grind

theorem boundary (k : Nat) :
    (∀ n, test «rav» k n) ↔ k=0 := by
  constructor
  · intro h
    simpa [test] using h 0
  · rintro rfl n
    simp [test]

end Talmud.WellOfficeInclusion
