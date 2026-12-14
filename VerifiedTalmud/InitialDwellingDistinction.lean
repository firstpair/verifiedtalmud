import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 31a:3-5. Rabbi Elazar reads formation in the lower region as a beginning, not permanent residence.
MODEL: Represent the text’s three successive periods using numbers one to nine. Test a claim of remaining in the first region through an elapsed month, without physiological assertions.
-/
namespace Talmud.InitialDwellingDistinction
open Catalog

def test (v : Person) (n : Nat) := v=«rabbi-elazar-b-pedat» ∧ (0<n ∧ n≤3)

theorem criterion (n k : Nat) (p : test «rabbi-elazar-b-pedat» n) :
    test «rabbi-elazar-b-pedat» (n+k) ↔ k≤3-n := by
  simp [test] at * <;> grind

theorem boundary (n : Nat) (p : test «rabbi-elazar-b-pedat» n) :
    3<n+3 ∧ n+3≤6 ∧ ¬test «rabbi-elazar-b-pedat» (n+6) ∧ n+6≤9 := by
  simp [test] at * <;> grind

end Talmud.InitialDwellingDistinction
