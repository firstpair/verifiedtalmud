import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 2b:11-12. The Gemara tests the identification of the poor person’s meal while keeping Rabbi Meir distinct from the Sages.
MODEL: Use separate times for the poor person, general Sabbath meal and priestly eligibility. Assume the disputed starting times actually differ.
-/
namespace Talmud.PoorMealTimeIdentification
open Catalog

def test (v : Person) (p g c : Nat) := v=«rabbi-meir» ∧ (g≠c ∧ (p=g ∨ p=c))

theorem criterion (p g c : Nat) (h : test «rabbi-meir» p g c) :
    (p=g ↔ p≠c) ∧ ¬(p=g ∧ p=c) := by
  simp [test] at * <;> grind

theorem boundary (p g c : Nat) (h : g<c) (k : test «rabbi-meir» p g c) :
    (p-g)+(c-p)=c-g ∧ (p-g=0 ∨ c-p=0) := by
  simp [test] at * <;> grind

end Talmud.PoorMealTimeIdentification
