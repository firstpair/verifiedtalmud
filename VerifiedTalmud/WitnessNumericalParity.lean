import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 5b:17-21. Shimon ben Shetah demands discrediting both witnesses while the Mishnah allows two to discredit even a larger party.
MODEL: Contrast the number challenging with the number successfully challenged. Extend full coverage to the larger cited parties as an explicit modeling assumption and test the two requirements only.
-/
namespace Talmud.WitnessNumericalParity
open Catalog

def test (v : Person) (c n a : Nat) := v=«shimon-b-shetach» ∧ (2≤n ∧ n≤100 ∧ c=2 ∧ a=n)

theorem criterion (n a : Nat) (q : 2≤n) (h : n≤100) :
    test «shimon-b-shetach» 2 n a ∧ 2<n ↔ a=n ∧ 2<a := by
  simp [test] at * <;> grind

theorem boundary (n a : Nat) (q : 2≤n) (h : n≤100) (k : a≤n) :
    ¬test «shimon-b-shetach» 2 n a ↔ 0<n-a := by
  simp [test] at * <;> grind

end Talmud.WitnessNumericalParity
