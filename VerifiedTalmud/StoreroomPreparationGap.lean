import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 20b:12-13. Abaye asks whether preparation suffices for the storeroom to have priority over an intervening cattle barn.
MODEL: Assume preparation precedes actual storage. Compare two possible starting points for the explicit earlier-barn exception with strict precedence, leaving the question unresolved.
-/
namespace Talmud.StoreroomPreparationGap
open Catalog

def test (v : Person) (b : Prop) (p s c : Nat) := v=«abaye» ∧ (p≤s ∧ (b ∧ c<p ∨ ¬b ∧ c<s))

theorem criterion (p s c : Nat) :
    test «abaye» False p s c ∧ ¬test «abaye» True p s c ↔ p≤c ∧ c<s := by
  simp [test] at * <;> omega

theorem boundary (p s c : Nat) (q : test «abaye» True p s c) :
    test «abaye» False p s c ∧ s-c=(p-c)+(s-p) := by
  simp [test] at * <;> omega

end Talmud.StoreroomPreparationGap
